# How many inequalities does the quadratic caller need?

[Review 66](../../../jca/agent-collab/thesis-review-66.md) studies the guard
`x ≥ 0`, the child `(z−1, x−2z+1)` and the caller `(N,N²)`. The proofs here
give two stronger lower bounds and check the compact construction.

| Representation | Verified count | At N = 1024 |
| --- | --- | --- |
| Public conjunction | Exactly N+2 facets suffice and are necessary | 1026 |
| Lift with one affine update | N < s² for s inequalities | At least 33 |
| Lift with fresh openings, N = 2^m | 2m+3 inequalities and m private indices suffice | 23 and 10 |

The latter two rows give bounds. They leave the exact minima open.
Run `lake build JCA.Arithmetic` from `lean/`. The entry points are
[`separation`](Separation.lean), [`optimum`](Cap.lean),
[`Affine.strict_lower`](Drop.lean) and [`no_uniform`](Obstruction.lean).

## Rational semantics

The integers `d,z,x` with `d > 0` represent the rational point
`(z/d,x/d)`. Each row has integer coefficients after clearing
denominators. Its slack numerator is `az+bx+cd`.
[`admits_scale`](Public.lean) preserves satisfaction under a common
positive rescaling. [`representation_independent`](Separation.lean)
relates presentations with different denominators by cross multiplication.

[`Typing`](Orbit.lean) requires the guard and closure at **every**
admitted point. The caller need only belong to the typing. After k steps
the second numerator is `x−2kz+k²d`. The caller gives `(N−k)²` at
denominator one. The point `(N,N²−1)` first fails at step N.
The cap `z ≤ Nd` and the N+1 nonnegative numerators for k from zero to N
give exactly the safe points under that cap. The child preserves the cap.
Its last inequality follows from the parent's last inequality and the cap.

## Why the public bound is exact

[Public.lean](Public.lean) proves the original ⌈(N+1)/2⌉ row bound.
At contact `(j,j²)` some active row must have positive x coefficient.
Otherwise a small downward perturbation stays in the typing but fails at
step j. A single line can pass through at most two contacts.

[Facets.lean](Facets.lean) chooses a particular row at each contact.
Move a little to the left along the steepest active lower bound in that
direction. The actual child lies to the left, so the upper bounds allow
that direction. A sufficiently short rational step preserves every
inactive inequality too. The chosen supporting line therefore contains a
feasible segment. A third feasible point off the line witnesses full
dimension. Safety at depth j forces the ordinary slope of that segment
to be at most 2j. A line through any later contact k would have slope
j+k. Hence all N+1 chosen supporting lines are distinct.

[Cap.lean](Cap.lean) adds the remaining facet. The orbit continues to
arbitrarily negative z, where the quadratic x excludes any linear upper
bound on x. Without a vertical cap, all rows would admit one ray from
the origin with arbitrarily large positive z and only linear growth in x.
The tightest cap cuts that ray and admits a vertical segment there.
`all_facets` exhibits N+2 pairwise distinct supporting lines, each
containing two distinct feasible points. `sharp_lower` counts the rows
even with duplicates or redundant inequalities. The explicit
`publicRows N` attains the bound.

## Compact lift

[Fold.lean](Fold.lean) splits the horizon 2c at its midpoint. The next
private numerator u satisfies `u ≥ z−cd` and `u ≥ cd−z`. The smaller
horizon starts at u with second numerator `x−2cz+c²d`. Either sign gives
the corresponding half of the old interval. Monotonicity makes loose
openings sound. The maximum of the two lower bounds gives a tight
opening whenever the original inequalities hold.

[Rows.lean](Rows.lean) generates actual sparse inequalities. The last
two accumulate the changes to x. The rows use 12m+7 coefficient
occurrences with magnitudes at most 2^(2m). [Encoding.lean](Encoding.lean)
gives an injective binary encoding on rows obeying that bound. Its length
for this lift is `m+1+(3m+5)(12m+7)+2(2m+3)+1` bits, including delimiters
and m. This is one explicit encoding of the constraints.

[`Project`](Separation.lean) allows private coordinates to use a finer
common denominator than the public point. Projection still equals the
capped typing. `project_child` opens the child afresh on its public
denominator regardless of the parent opening.

## One affine update

[Support.lean](Support.lean) works with homogeneous integer tuples,
one positive denominator and s nonnegative inequality slacks. Optional
hull equations must be closed under addition and integer extrapolation.
A linear observation f nonnegative on this domain is positive at v
exactly when some positive slack of v forces positivity of f everywhere.
Otherwise, for every such slack there is a feasible zero of f where that
slack is positive. Add these witnesses to get a zero u. For large k,
`ku−v` remains feasible but has negative f. This gives the support
implication directly.

[Affine.lean](Affine.lean) assumes one update on the whole lift, with
linear guard and updated slacks in homogeneous coordinates. It allows
positive rescaling of the public result. A rational affine matrix cleared
of denominators meets the linearity requirement by `Linear.compose`.
Each edge says that the current positive slack forces the next one.
The resulting graph accepts exactly the lengths other than N.

[Walks.lean](Walks.lean) bounds the last missing length of a graph on d
vertices by **N < d²**. Choose a later accepted length congruent to N
modulo every possible short cycle length. Among the first d+1 vertices
find a repeat after a prefix of length i and a cycle of length p. Keep
the prefix. Shorten only the suffix, preserving its length modulo p.
The result has length below `i+dp ≤ d²` because `i+p ≤ d`. If N were
at least d², inserting cycle copies would give an accepting walk of
length N.

[Drop.lean](Drop.lean) removes the denominator vertex. It starts active
and has a self-loop. If N ≥ s, any path from it to an output could be
shortened to at most s steps, then padded to N. So the remaining s
vertices suffice. [Obstruction.lean](Obstruction.lean) instantiates
the lower bound for sparse rows. It rules out any single homogeneous
linear update for the generated lift when m ≥ 9.

These proofs concern the mathematical typings. They do not verify the
compiler's recognition algorithm, search budgets or runtime. The graph
argument needs no assumption about a positive matrix realization.
