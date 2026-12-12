# Two rows over rational trees

Each slot on a row equals a finite term with a constructor at its root.
That term may read any ordinary coordinate. The consequent is a finite list
of equations. An answer projects one finite system of equations onto the
public coordinates. Its models must activate each row and satisfy every
activated consequent.

`answer_iff` characterizes existence of an answer. It assumes a constant,
finite coordinate rosters, different heads on the two pins of each slot,
and distinct pairs of slot values for every pair of valuations. Choose a
valuation satisfying each row. At every ordinary coordinate the pair of
observations must be `Generated`. It either reproduces a slot pair or has
a common constructor with recursively related children. The relation
allows cycles.

* `forward` obtains a graph from rational unification. A changing head
  forces a bare parameter. Distinct slots force distinct parameters.
  Replay freezes all other parameters at the constant. The remaining
  equations form a guarded system with a unique rational solution.
* `converse_generated` restricts the relation to the finite product of
  the observations' descendant sets. One outgoing instruction per pair
  gives a finite graph. Guarded uniqueness leaves just the chosen
  valuation on each activated row.
* `converse` handles finite derivations directly. It writes one equation
  per ordinary coordinate and uses no private variables.

`Controls` checks a loop through a slot, a loop that requires coinduction,
and an impossible reversal of a slot pair. The criterion quantifies over
rational valuations. It supplies no bound on witness size or decision
procedure.

Run `lake build JCA.RationalReplay` from the Lean directory.
