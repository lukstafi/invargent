---
title: "JCA Round 49: Ground hypotheses need no wrapper"
date: 2026-12-09
---

**Result.** Round 23 wraps every node of a source term in a unary symbol $W$. For ground hypotheses the two-chain reduction of round 24 is correct without it. Endpoints are then the hypothesis sides themselves, each midpoint is a constant, and each rigid equation has its own list constructor. This is the instance of Proposition 10 in the paper draft, which departs from the rounds at this point. [Round 23](round-23-two-rigid.html) · [Round 24](round-24-two-branches.html)

## The instance

Take rigid equations $E_i\vdash s_i\doteq t_i$ with ground hypotheses, split into two groups whose hypothesis sets form chains. For each hypothesis $e=(l\doteq r)$ of $E_i$ introduce a constant $K_{i,e}$. The edges of $i$ are the pairs

$$(l,\;K_{i,e})\qquad (K_{i,e},\;r)\qquad (C_i(t_i,N),\;N).$$

Each edge has two slots and a marker symbol $M_{i,b}$. In the row that checks $i$ the two slots of an edge equal its two endpoints. In the other row both equal $M_{i,b}(\vec c_i)$, where $\vec c_i$ lists the data, the proof coordinates of the other group, and the proof coordinates of the rigid equations before $i$ in its group. The conclusions are $Y_i\doteq C_i(s_i,Z_i)$ in the checking row and $Y_i\doteq Z_i$ in the other.

## What the wrapper did, and why it is not needed here

In round 23 a hypothesis side may be a bare variable $x$. The wrapper did two things for such a side.

*It gave the endpoint a root.* The proof that a slot is a bare parameter compares roots: the slot's value is an endpoint in one row and a marker in the other. A bare $x$ can take a marker as its value, and then the two roots agree. With ground hypotheses an endpoint is a ground source term, a constant $K_{i,e}$, a term $C_i(t_i,N)$ or $N$. None has a marker at its root. The two endpoints of one edge also have different roots, which keeps the two slots of an edge distinct.

*It reset the count.* The converse interprets terms in pairs of a congruence class and a number, where only $C_i$ adds to the number:

$$C_i\bigl((u,m),(v,n)\bigr)=\bigl(v,\;n+[\,u\ne\text{class of }t_i(d)\,]\bigr).$$

The two values of a slot must have the same interpretation. A variable endpoint could be supplied with a list, whose count is not zero, and $W$ set it back to zero. A ground source term has count zero already. So have a midpoint and a marker, by definition.

A goal side may still be a bare variable. The goal $s_i$ occurs only as the head of a list cell, in $C_i(s_i,Z_i)$, and $t_i$ only in the end edge $C_i(t_i,N)$. The operation $C_i$ reads the class of its head and discards the head's count. So a list inside the value of a goal variable changes nothing. The end edge has the same interpretation as $N$, because its head has the class of $t_i(d)$ and adds zero.

The rest of the converse is that of rounds 23 and 24. Ground the parameters that are not slots, rebuild one instance per row, project with the map that sends $C_j(u,v)$ to the projection of $v$ and a midpoint or marker of $l\doteq r$ to $l$, and compare the two values of $Z_i$.

## A search for answers

The scripts of rounds 23 to 25 verify answers that they build. None searches for an answer on an instance that should have none. [The script](round-49-ground-edges.py) does both for the instance above.

It replays three certificates, among them the three-constraint system of round 24, and rejects a spoiled one. It then enumerates candidate answers for systems of two rigid equations, one per group. The slots are distinct parameters. Data range over all terms with at most three nodes over the symbols of the instance and one further parameter. A candidate pair $(Y_i,Z_i)$ must satisfy the conclusion of the row that checks $i$. If the pair is equal once a variable stands for each marker, it satisfies the other row for every marker. Otherwise it can do so only by spelling a marker out, and the marker's arguments then determine the other proof. Every remaining combination goes to a unifier.

| System | Proof coordinates | Pairs examined | Answers |
|---|---|---|---|
| $\vdash x\doteq a$ and $\vdash x\doteq a$ | all terms of at most 6 nodes | 14,970 | 9 |
| $\vdash x\doteq a$ and $\vdash x\doteq b$ | same | 24,956 | 0 |
| $\vdash a\doteq x$ and $\vdash x\doteq b$ | same | 58,520 | 0 |
| $\vdash a\doteq b$ and $\vdash a\doteq a$ | same | 794 | 0 |
| $\vdash f(x,a)\doteq f(b,x)$ and $\vdash x\doteq x$ | same | 13,248 | 0 |
| $a\doteq b\vdash a\doteq b$ and $\vdash a\doteq a$ | lists of at most 4 heads | 700,508 | 215 |
| $a\doteq b\vdash a\doteq a$ and $\vdash a\doteq b$ | same | 700,508 | 0 |
| the same system, markers without arguments | same, with every slot allowed | 5,485,852 | 1,210 |

Answers appear exactly for the solvable systems. Every answer of the first row projects to the solution $x=a$. The last row is the leak of round 23: without protected coordinates the second proof borrows the slots of the first, and the search finds the borrowed proof that round 23 wrote by hand.

The bounds are small. A list of four heads holds two rewrite steps. The searches show that no short answer contradicts the proposition. They do not replace its proof.

~~~sh
python3 jca/agent-collab/round-49-ground-edges.py   # about four minutes
~~~
