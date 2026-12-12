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
a single one-way rule and rejects its reverse. The last section describes how to
use it in a guarded implication. That section is a mathematical argument.
The Lean theorem ends at the two-call interface.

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

## Applying the interface to reflexive weak escape

Here is the reduction argument on a **larger fixed finite signature**.
Keep two additional symbols f/2 and a/0 for the guard and packing.
The following steps use the guard argument of
[Round 39](../../../jca/agent-collab/round-39-weak-conjunctions.md)
and the prefix of Round 40. They are outside `Tracks.two_calls`.

1. Let X be all the test data D and lists z. Write S(X),T(X) for
   the two sides of all requests in `TwoCalls`, with the probes first.
   Thus the first k entries are L(X) and the marker constants, where k
   is the number of ports. Every entry is a term in X. Let J(X,n)
   list X, n and the two packed observations at tag a with payloads
   S(X) and T(X). The displays in J are proper subtrees.
2. Use the prefix ∃G ∀r,K ∃H ∀X,n ∃E. Substitute and designate K and
   all ports n. Permit every read except K reading r. The premise is
   G=J(X,L(X)). Require in the conclusion n=L(X), H=f(r,r),
   E=Mᵣ(S(X)), K=Mᵣ(T(X)). Here M is the Round 39 packed list, with
   the tag in the left child of its root and at every payload.
3. From a two-call solution, present G=J(X₀,n), H=f(r,r), E=Mᵣ(P(n))
   and K=Mᵣ(Q(n)), using the respective bodies for the two observations.
   Relevance follows from the guard. For validity use n:=w and K:=E.
   G can play J(X₀,w) immediately. The two observations agree for every
   tag. Every atom containing a port passes reflexive weak scope since
   that port lies in the last universal block. Without a port, the K
   equation mentions only K and r among universals.
4. Conversely, ground private names at an ordinary active point. In
   the ordinary MGU vary the retained tag representative and hold
   the other residuals fixed. The premise stays true. The guard, data
   and ports stay fixed, H varies as f(r,r), and both observations
   have the prescribed packed forms. In particular H,E,K cannot be
   unbound names. H has the open form f(u,u) for the tag representative
   u. Its root cannot be a free parameter, and each child must vary
   with u and admit every root. This also determines H in validity.
   Specialize the data representatives to X₀ in both
   the ordinary and the generic winning evaluations. If G is unbound,
   its value at tag a properly contains both observations, so it cannot
   occur in either. The remaining residuals besides the tag can only
   be port names. Use an idempotent MGU that leaves its residuals
   unbound. Each such name denotes its own residual. In particular
   an unbound port has exactly its prescribed Lᵢ as ordinary value.
5. Leave the tag as a rigid letter in the ordinary variation. Every
   strict ancestor of a payload carries that letter. The fixed residuals
   cannot supply one of these ancestors, and the bare tag cannot supply
   a fork. Thus both open bodies have the packed skeleton down to every
   payload. In particular K has the bare tag as first child and a
   compound second child. In generic validity fix every dummy universal
   at a. The only readable generators for K that can carry the tag are
   H and E, both compound. H has the wrong second child. Therefore the
   witness must copy E. Grounding the tag at a gives two bodies at
   each payload with their prescribed ordinary values and equal second
   values. Unused ports can be added as unused arguments. The second
   port assignment is arbitrary, exactly as allowed by `TwoCalls`.
   Map any foreign constructor to junk in the extracted bodies and
   data. This commutes with evaluation and fixes the request terms.

Combined with the fixed directed source family of
[Round 17](../../../jca/agent-collab/round-17-three-branches.md), the
argument gives a route to r.e.-hardness for identical parameter sets
and reflexive weak escape on that enriched signature. The external
source hardness and the guarded packing transfer are not kernel checked
here.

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

Here is a proposed coding for the rest of the transfer. The decoder
and its substitution argument below are on paper. Number the marker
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
throughout all tests. Together with the binary probe lemma this provides
a candidate route to the smallest branching signature. Formalizing the
decoder and plugging the tests into the prefix game remain further work.
