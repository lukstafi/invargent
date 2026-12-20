---
title: "JCA Round 48: Two implications are the typing constraint of a two-case match"
date: 2026-12-09
---

**Theorem.** Let $I$ be a JCA instance with two implications over a signature $\Sigma$, in which each premise is unifiable together with its conclusion. There is a recursion-free function with one match of two cases, over four declared datatypes, whose typing constraint has a solution in the sense of thesis Definition 3.5 exactly when $I$ has an answer over $\Sigma^+$. Here $\Sigma^+$ is $\Sigma$ with the four datatypes and the function arrow. The argument types of the function under those solutions are $T(P)$ for the answer patterns $P$ of $I$, and each occurs with the result type $R$. An instance that fails the hypothesis has no answer. With round 25 it is undecidable whether such a function has a type under which both cases are reachable. This answers question 6 of the November stocktake. [Two implications](round-25-binary.html) · [Question 6](../Herbrand_JCA.html#research-directions)

## The program

Let $I$ consist of $D_1\Rightarrow C_1$ and $D_2\Rightarrow C_2$ over variables $v_1,\ldots,v_n$. If some $D_i\land C_i$ is not unifiable, $I$ has no answer, and the script refuses the instance. Otherwise let $\mu_i$ be an idempotent most general unifier of $D_i$ with residual variables $\vec\beta_i$, and let $\nu_i$ be an idempotent most general unifier of $C_i\mu_i$ with residual variables $\vec\gamma_i$. The residual variables of $\mu_i$ are among $\vec v$, and those of $\nu_i$ among $\vec\beta_i$.

Declare a type constructor for every symbol of $\Sigma$, datatypes $T$ with $n$ parameters, $E_1$, $E_2$ and $R$, and the constructors

$$K_i:\forall\vec\beta_i.\ E_i(\vec\beta_i)\to T(\vec v\mu_i),\qquad U_i:\forall\vec\gamma_i.\ E_i(\vec\beta_i\nu_i)\to R.$$

The program is `function K1 w -> U1 w | K2 w -> U2 w`. The result indices of $K_i$ spell out the solutions of $D_i$. The argument type of $U_i$ spells out the solutions of $C_i$ among them.

## The constraint that the thesis generates

The thesis writes the result indices of a constructor as variables under a constraint, so $K_i$ has the type $\forall\vec\alpha\vec\beta_i[\vec\alpha\doteq\vec v\mu_i].\,E_i(\vec\beta_i)\to T(\vec\alpha)$. Three rules of Tables 3.6 to 3.8 apply to case $i$ at the function type $\delta_1\to\delta_2$. [Thesis, Tables 3.6 to 3.8](../../doc/lukstafi-phd-thesis.pdf#page=47)

- The rule that checks the pattern against the scrutinee gives $\exists\vec\alpha'_i.\ T(\vec\alpha'_i)\doteq\delta_1$.
- The rule that opens the pattern gives the premise $T(\vec\alpha_i)\doteq\delta_1\land\vec\alpha_i\doteq\vec v\mu_i$ under $\forall\vec\alpha_i\vec\beta_i$, and the type $E_i(\vec\beta_i)$ for $w$.
- The rule for a constructor application gives the conclusion $\exists\vec\gamma_i.\ \vec\beta_i\doteq\vec\beta_i\nu_i\land R\doteq\delta_2$.

In the normal form of Proposition 3.4 the prefix is $\exists\delta_1\delta_2\vec\alpha'_1\vec\alpha'_2$ followed by $\forall\vec\alpha_i\vec\beta_i\,\exists\vec\gamma_i$ for both cases. There are four implications. Two are $\top\Rightarrow T(\vec\alpha'_i)\doteq\delta_1$. The other two are

$$T(\vec\alpha_i)\doteq\delta_1\land\vec\alpha_i\doteq\vec v\mu_i\ \Rightarrow\ \vec\beta_i\doteq\vec\beta_i\nu_i\land R\doteq\delta_2,$$

with $\vec\gamma_i$ free in the conclusion.

Definition 3.5 asks three things of a solution $F$. It entails the implications. It is valid under the prefix once its fresh variables are replaced by terms. Every implication whose premise is satisfiable keeps a satisfiable premise together with $F$. The thesis remarks that this allows dead code, namely a case whose premise is unsatisfiable on its own. Here all four premises are satisfiable. So the third condition is consistency for all of them, and both cases are reachable under every solution.

The earlier sketch of this result took the constraint to be $\forall\vec\beta_i.(\vec\alpha\doteq\vec u_i(\vec\beta_i)\Rightarrow\Phi_i)$. The generated constraint differs in three places, and none changes the result. The scrutinee type gets the conjunct that forces its shape. The pattern's indices $\vec\alpha_i$ are universal variables of their own. The instantiation variables $\vec\gamma_i$ are existential variables of the prefix, so a solution has to define them.

## Proof

Two facts about the unifiers. Given $\delta_1=T(g)$, the premise of case $i$ holds exactly if $g$ satisfies $D_i$, and it then sets $\vec\beta_i$ to the corresponding components of $g$. A tuple $b$ satisfies $C_i\mu_i$ exactly if $b=\vec\beta_i\nu_i[\vec\gamma_i:=c]$ for some $c$, and $c$ is then the corresponding part of $b$.

*From an answer.* Let $P$ be an answer pattern of $I$ over $\Sigma^+$. Let $F$ consist of $\delta_1\doteq T(P)$, $\delta_2\doteq R$, $\vec\alpha'_i\doteq P$, and an equation between each variable of $\vec\gamma_i$ and the corresponding variable of $\vec\beta_i$. Under the premise of case $i$ the pattern satisfies $D_i$. By relevance it satisfies $C_i$, so $\vec\beta_i$ satisfies $C_i\mu_i$, and the conclusion holds with the chosen $\vec\gamma_i$. An instance of $P$ that satisfies $D_i$ gives consistency. For validity, ground the parameters of $P$. The universal variables are not constrained, and each $\vec\gamma_i$ is a term in $\vec\beta_i$, which stands to its left.

*From a solution.* Let $F$ be a solution. It entails $\delta_1\doteq T(\vec\alpha'_1)$, so the values of $\delta_1$ in its solutions are the instances of $T(P)$ for a tuple $P$ of types. Validity makes the public relation of $F$ pass the prefix game, under the leading and the trailing convention alike. By the prefix criterion, $\vec\alpha_i$ and $\vec\beta_i$ are distinct parameters in the pattern of $F$ and occur nowhere in $P$. So $F$ has a solution for every instance $g$ of $P$ and every value of these variables. If $g$ satisfies $D_i$, choose the values that satisfy the premise of case $i$. The conclusion says that the components $\vec\beta_i$ of $g$ satisfy $C_i\mu_i$, so $g$ satisfies $C_i$. This is relevance of $P$ for $I$. A solution of $F$ together with the premise of case $i$ has $\delta_1=T(g)$ for an instance $g$ of $P$ that satisfies $D_i$, which is consistency. $\square$ [Prefix criterion](round-18-signature-boundary.html#parameter-free-quantifier-prefixes)

A solution fixes the result type to $R$ only where a case applies. Take the premises $x\doteq y$ and $x\doteq z$ with empty conclusions. InvarGenT infers `∀a, b, c. T (b, c, a) → R` for the translation, and it also accepts the annotation `∀a. T (a, R, R) → a`, where both cases apply only at $a=R$.

## The signature of types

A tuple of types is a tuple of terms over every type constructor in scope. New symbols can create answers. Over two constants $A,B$ take

$$h\doteq A\land k\doteq B\Rightarrow\top,\qquad u\doteq v\Rightarrow h\doteq B\land k\doteq A.$$

The terms for $h$ and $k$ are distinct parameters. Over constants alone, one equation between the terms for $u$ and $v$ cannot fix both. With a binary symbol $g$ the terms $g(h,k)$ and $g(B,A)$ do. In a program the function arrow is always such a symbol. InvarGenT accepts the annotation `∀a, b. T (a, b, (a → b), (B → A)) → R` on the translation of this instance, and rejects it with the two constants exchanged. So the constraints of programs are never constraints over a monadic signature, and the decision procedure of round 18 says nothing about them. [Monadic signatures](round-18-signature-boundary.html)

The hard instances keep their status under such extensions. Let $\Sigma$ extend $\{f,a\}$, and let $\pi$ map terms over $\Sigma$ to terms over $\{f,a\}$: it keeps variables, $f$ and $a$, and sends a term with any other root to $a$. Then $\pi(u\sigma)=\pi(u)(\pi\circ\sigma)$, and $\pi$ fixes the terms of an instance of round 25. Take an answer of such an instance over $\Sigma$. The slot argument uses only the roots of slot values and the occurs check, and the replay uses only that slots are free. Both apply over $\Sigma$ and give a pattern over slot parameters with one instance per row. Apply $\pi$ to the pattern and to both instances. A slot still has the value $a$ in its checking row and a marker or patched template in the other. The decoding of round 25 starts from exactly these data and returns a solution of the source system. [Decoding](round-25-binary.html)

The thesis has a second sort for numeric indices. A numeric term can occur in a type only below $\mathrm{Num}$, which $\pi$ sends to $a$. We have not checked the two-sorted case beyond this remark.

## Replay

[The script](round-48-programs.py) translates any instance with two implications. With an InvarGenT executable it runs the program, without the export to OCaml, and checks an inferred type against the instance with the unifier of round 25. Where an answer is known, it also submits that answer as a type annotation, and a spoiled copy of it. The table is from revision `2ece434` on an M4 Pro, with the tool's default budgets and 900 s per run.

| Instance | Indices | Index nodes, depth | Inference | Known answer as annotation |
|---|---|---|---|---|
| Thesis Example 4.3 | 3 | 14, 1 | `∀a, b. T (a, F (b, a), b) → R` | |
| A slot, solvable | 4 | 18, 1 | `∀a, b. T (a, F (A, b), b, F (A, b)) → R` | |
| A slot, unsolvable | 3 | 14, 1 | term abduction fails | |
| Two constants | 4 | 13, 0 | term abduction fails | accepted, with $T$ or with the arrow |
| $\vdash a\doteq a$ and $\vdash a\doteq a$ | 8 | 420, 13 | term abduction fails, 0.2 s | accepted |
| $\vdash a\doteq b$ and $\vdash a\doteq a$, unsolvable | 8 | 472, 14 | term abduction fails, 0.3 s | |
| $a\doteq b\vdash a\doteq b$ and $\vdash x\doteq x$ | 13 | 796, 21 | term abduction fails, 1.5 s | accepted, 0.1 s |
| Three constraints of round 25 | 71 | 65,788, 194 | no result in 900 s | no result in 900 s |
| Fixed pair of round 26, empty word | 58 | 39,200, 130 | no result in 900 s | accepted, 106 s |
| Fixed pair, word $b$ | 58 | 41,176, 167 | no result in 900 s | no result in 900 s |
| Fixed pair, word $c$, unsolvable | 58 | 41,184, 167 | no result in 900 s | |

Every spoiled annotation is rejected with a type mismatch, within three seconds.

InvarGenT infers no type for an instance of the reduction, not even for the smallest solvable one. An answer of such an instance is a pair of proofs written as lists, and term abduction proposes equations between subterms of the constraint. It does check the proofs when they are supplied, up to the fixed pair with the empty word. On the two largest annotated programs the compiler grew to between 8 and 11 GB before the limit. The answers there share large subterms, which the source syntax writes out and the tool unifies as trees.

The reduction for a fixed machine fits in declarations of 140 to 230 kilobytes with index terms of depth 130 to 194. Declarations that programmers write are small.

## What remains open

Naming every compound subterm by a variable that both premises define bounds the depth of the equations in an instance. It does not bound the depth of index terms, because the translation writes the unifier of a premise into the result indices of $K_i$, and the unifier nests the named subterms again. We do not know whether index terms of bounded depth make answer existence decidable.

~~~sh
python3 jca/agent-collab/round-48-programs.py                      # translation only
python3 jca/agent-collab/round-48-programs.py --compiler _build/install/default/bin/invargent --timeout 900
python3 jca/agent-collab/round-48-programs.py --save programs      # write the .gadt files
python3 jca/agent-collab/round-48-programs.py --save DIR --save-annotated  # also write _annot.gadt for known answers
~~~
