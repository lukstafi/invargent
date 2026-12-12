# Three plain monadic implications for word equations

[Groups.reduction](Reduction.lean) takes a word system to three
implications with **no prefix**, over the original alphabet. The
signature has a constant a, two distinct unary letters g and b, and
no branching symbols. The third implication is a required partial
example. For comparison, the [two-row compiler](../Tandem/README.md)
uses a prefix to force which input each output reads.

## Detecting a group

With n word and gate names, give group i one principal input and
n+1+(n+2)i extra inputs. Pair each input Hᵢⱼ with an output Yᵢⱼ.
Each group has a single datum Zᵢ. The intended assignment for a
word wᵢ uses a different parameter at each input, applies wᵢ to that
parameter at the corresponding output, and stores wᵢ(a) at Zᵢ.

[Rows](Rows.lean) writes three tests.

1. When every Yᵢⱼ = Zᵢ, require every Hᵢⱼ = a. Test the gates on the
   Z values as described below.
2. When every Hᵢⱼ = g^(i+1)(a), require the outputs within each group
   to agree.
3. Require an example. Within each group it gives distinct ground
   values to the extra inputs. It also supplies the products.

The first two witnesses force every input to be a bare parameter.
Every such parameter must occur in some Y or Z, or varying it would
break test 1. Compare the first witness with the assignment for test 2
that keeps all other parameters fixed. Each output in one group grows
by the same amount. An output reading an input of group i grows by i+1.
Every other output either reads a different group or stays fixed.

[Counting](Counting.lean) identifies the groups even if parameters
occur in the Z values. Of the distinct extra inputs of group i,
at most n can appear in those n data. At least one therefore appears
in an output. There are n possible positive changes and just n output
groups, so each change identifies one group. The gap between group
sizes exceeds n+1. Even with the data, a smaller output group cannot
hold all the extra parameters of a larger input group. Starting at the
largest forces the identity matching. [Read](Read.lean) concludes that
each output reads an input of its own group.

## Reading a product

[Gate compilation](Gates.lean) tests unit, letter and copy gates on
the data at the first witness. For a product xy = z it equates the
gate datum to the datum for x. In the example connect the principal
input of the gate to the principal output for y. Require the principal
outputs of the gate and z to agree.

The principal inputs for word names take g(a). Extra input j of group
i takes the word gʲ b gⁱ b on a. Reading from the right, the latter
[ending](Ends.lean) identifies group i under any added prefix.
The gate output therefore cannot be using an extra gate input.
If y and z are different names, both their principal outputs have
to use the genuine ending g. If the names coincide, their endings
already agree. [Product](Product.lean) cancels the common tail.
[Encode](Encode.lean) supplies the converse by assigning all inputs
independently.

## Replay

From the repository root run

```sh
cd lean
lake build JCA.Groups
lake env lean --stdin <<'LEAN'
import JCA.Groups
open JCA.Groups
#eval Controls.count true
#print axioms arbitrary
#print axioms three_sat
LEAN
```

[Controls](Controls.lean) tests X = ab twice and the contradictory
variant with X = ba in the second equation. The positive instance has
26 groups, 19,682 coordinates and 9,820 equations in the example.
