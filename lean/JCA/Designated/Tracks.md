# Two port-dependent observations can enforce a direction

[Round 40](../../../jca/agent-collab/round-40-reflexive.md) leaves a
question about reflexive weak escape when every substituted parameter
is designated. The second observation can then use the ports as freely
as the first. On the original example, this admits a path that traverses
a rule backwards.

[TwoCalls.lean](TwoCalls.lean) proves a new result about the resulting
**two-call problem**. A fixed family of simultaneous tests can force
directed reachability even though each test is symmetric. The theorem
is `JCA.Designated.Tracks.two_calls`. [TrackControls.lean](TrackControls.lean) accepts the forward query for
a single one-way rule and rejects its reverse. [Boundary.lean](Boundary.lean) carries
this result through a guarded implication to every signature with a
constant and a branching constructor.

## The two-call theorem

Take a finite ranked signature, a finite list R of directed ground
rules, two terms u and v over a fixed finite set of variables, and any
ground tree a. On one side of the equivalence we ask for a common ground
assignment d with a directed path from u(d) to v(d). A rewrite may occur
under any constructor. [Contextual.lean](Contextual.lean) proves the
equivalence with parallel steps.

On the other side, ordinary data determine a left column L of port
values and a list of requested pairs (s,t). Every pair gets two
independent term bodies P,Q over **all** the ports. The conditions are

    P(L) = s       Q(L) = t       P(w) = Q(w)

for a single unknown second column w. The probes request in addition
the pairs (Lᵢ,mᵢ), where mᵢ is a marker constant. Each probe also gets
two unrestricted bodies. The number of ports, data coordinates and
requests depends only on the fixed signature, rules and variable set.

Every Lᵢ has a nonmarker root. A body that gives mᵢ at L must therefore
be constant. A body giving Lᵢ here and mᵢ at w must be a bare port.
All columns (Lᵢ,mᵢ) are distinct. These bare ports exhaust the inputs
by [Probes.lean](Probes.lean). Rename them so that w is exactly the
marker column. Two inputs may have identical ordinary values. The proof
only needs pairs of values to be distinct.

Each comparison edge (x,y) supplies two ports with ordinary values x
and y and the same marker. At a pair of matching constructors, compare
their children independently. One can also match either endpoint with
its literal marker. [Join.lean](Join.lean) and [Calls.lean](Calls.lean)
prove that these possibilities describe exactly equality at the marker
call. We call this symmetric relation Near. Two consecutive comparisons
in general cannot be collapsed to one.

## Seventeen copies

Each ground source node carries a colour. A colour consists of a phase
and an index modulo 17. The two phases generate data and simulate
rewriting. The following differences are between indices.

* In one phase, horizontal neighbours differ by 1. The three temporal
  predecessors of i are i+3, i+7 and i+8.
* From the data phase to the simulation phase, the predecessors of i
  are i, i+2 and i+5.
* Forget direction and add loops when comparing colour constants.
  [Colours.lean](Colours.lean) verifies that the three predecessors of
  each kind have exactly one common neighbour in this graph, the
  intended destination.

Write xᶜ for the copy of a tree x with colour c on every node. At a
directed temporal edge c to d include a comparison edge from lᶜ to rᵈ
for each rewrite l to r of this phase. Comparing three copies of x,
in the three predecessor colours, with a single raw target forces that
target to be yᵈ for some y. Every tag of the target must be a common
neighbour. A marker would need **both** its distinct endpoint colours
to be common neighbours. [Purity.lean](Purity.lean) proves this for
arbitrary targets. Once the colours are fixed, the reverse of a temporal
rewrite has the wrong colours. A temporal comparison gives a parallel
forward step. A horizontal comparison, or a comparison between phases,
gives equality after erasing colours.

## Comparing whole computations

Give a test its own list constructor and terminal constants. For a
start tree s and endpoints tᶜ introduce 17 unknown lists zᵢ. Compare
each list with its horizontal neighbour. For each temporal edge c to d,
compare the list obtained by prepending sᶜ to z꜀ with zᴅ. Each cell
has a separate colour tag. Include a terminal comparison edge

    cell(c, tᶜ, stop(c))   ~   stop(d).

The tags force the colour of the next cell independently of its head.
Horizontal neighbours must stop together. The horizontal comparisons
of their heads force a single underlying tree. Descending the tails
therefore reads a path from s to a tree whose copies equal the prescribed
endpoints. [Temporal.lean](Temporal.lean) proves both directions,
including the zero-step case. The endpoint values may be arbitrary
raw terms.

For each unknown datum, use a separate test in the data phase. Its start
is a. Its rules expand a to a constructor with every child a, one rule
per constructor. [Growth.lean](Growth.lean) proves that every ground
tree can be generated. The endpoint comparisons force each datum to be
the 17 copies of one tree. The interphase comparisons transfer these
values to the simulation phase. There the final test uses u and v on
those same data. [Directed.lean](Directed.lean) gives the equivalence.

[Catalogue.lean](Catalogue.lean) bounds all enabled marker indices.
The auxiliary syntax `Raw` allows more marker names and a junk
constant. [FiniteTracks.lean](FiniteTracks.lean) proves
`Tracks.finite_reduction`. All raw data, lists and proof expressions
may be restricted to the fixed finite catalogue. The proof replaces
each foreign marker by junk and checks that the replacement commutes
with both evaluations. A physical implementation can use one new
nullary symbol for each marker in the catalogue, one
nullary symbol for each colour and each stop, one constructor of arity
1+arity(g) for each source symbol g and one ternary cell constructor per
test. These are fixed when R, the source signature and variables are
fixed. The tests use s and t only as subterms, with 17 copies of each.

## One forbidden read

The [manuscript](../../../jca/paper/sections/designated.tex) gives the
uniform construction. The older argument for reflexive weak escape used
a second carrier H = f(r,r). The guard now contains both observations at
tag a as proper subtrees. This lets us dispense with H.

[Guarded.lean](Guarded.lean) uses one order of positions for both games.
G comes first, followed by the key k, the ports, the tag r, the data and
the output E. Under reflexive comparison the key and ports join the
universal block containing the tag and data. Under strict comparison
they join the initial existential block. Every substituted position
therefore passes its comparison with every universal.

[Extract.lean](Extract.lean) recovers open bodies from the ordinary
unifier. Vary the tag at an active row. Every ancestor of a payload
varies too, so the unifier exposes the constructor at that address.
The first child of each observation must be the bare tag representative.
In the generic game the key cannot read the tag. Only E can supply the
whole observation with that first child.

Keep each port leaf and freeze every other leaf at the ordinary row with
tag a. Idempotence excludes the two compound observation names. Size
excludes G. The remaining non-port leaves are retained inputs, which
the generic game copies. Evaluating the substituted port values at the
same row therefore gives one second column for all the extracted bodies.

[Asks.lean](Asks.lean) states the requests as open bodies.
[NativeTracks.lean](NativeTracks.lean) assigns a marker to each enabled
edge and collapses foreign markers to junk. [Enriched.lean](Enriched.lean)
adds the packing fork and constant and projects both back to junk.

## Protecting the probes with just f and a

One can also separate the two probe columns **below the root**.
[ProbeRoots.lean](ProbeRoots.lean) proves `Tracks.Binary.probe`.
Assume all left port values have form f(a,t), all right marker values
have form f(f(x,y),z), and every left value is larger in node count
than every marker. The right body cannot mention a port since even one
port would be larger than its entire ordinary value. The left body
cannot start with f. Its first child would have to produce a in the
ordinary row and a fork in the other. Only a literal can produce a
when every argument is compound. Therefore the left body is again a
bare port. This argument applies to arbitrary binary terms before
decoding.

[Decode.lean](Decode.lean) uses the following coding. Number the marker
constants from zero to m−1. Put h₀=f(a,a) and hᵢ₊₁=f(hᵢ,a). Use the
following encodings.

* Marker i is f(hᵢ,h₀).
* A list ends at h₁. Use b=f(h₀,h₂) and encode a list cell by
  f(f(b,x),tail). The box f(b,x) accepts an arbitrary binary value x.
* For every nonmarker symbol g, including constants and list constructors
  of the comparison problem, choose a distinct index j(g) greater than
  m+4. Encode g applied to its arguments by
  `f(a,f(h[j(g)],list(arguments)))`.

Every left endpoint has an ordinary symbol at its root. Its tag alone
is larger than any marker. Every right endpoint has the prescribed
compound first child. Encoding is injective on the displayed syntax,
and the two endpoints of each edge can be distinguished even with raw
data. In particular a change edge has different colours at its two
roots. A terminal edge has different list constructors at its ends.

A bottom-up decoder can distinguish an atom, a tag index, the boxing
flag b, a box, a nonempty list, a pending application and an object.
Only objects return a decoded term when read as an argument. Every
other state reads as junk. The combination rules follow the displayed
patterns. A tag followed by an atom gives the next tag. Tag indices
can overflow to a default state once larger than all useful indices.
A tag with second child h₀ gives a marker only at a marker index.
The combination of h₀ and h₂ gives the boxing flag. A box stores the
reading of its second child. A box combined with h₁ or a list prepends
its stored reading. An ordinary tag followed by h₁ or a list of the
correct arity gives a pending application. An atom followed by that
pending application returns an object with the indicated constructor
and decoded children. All unmatched combinations give a default
state. Thus a complete code returns the intended object even when data
arguments are raw binary trees.

At a port leaf both replacements are objects. The administrative
decisions above depend only on states, including tag indices and list
lengths. They never inspect object contents. Induction on a binary body
therefore supplies one abstract body for both readings. At a port use
the corresponding formal. At a box record the reading of the boxed
subexpression. At a completed ordinary application assemble the abstract
constructor with the recorded bodies. An unused or malformed result
reads as a literal junk term. The same decoder applies to ordinary data
throughout all tests. [BinaryTracks.lean](BinaryTracks.lean)
uses the probe pairs to prove that every second-column entry is an
encoded marker. Both columns therefore satisfy the substitution lemma.

[Source.lean](Source.lean) converts the fixed directed system of
`Repeated.Indexed.Source` to the two-call interface. The boundary
theorem fixes the prefix dimensions across all inputs. The manuscript
supplies the effectiveness and complexity arguments.
