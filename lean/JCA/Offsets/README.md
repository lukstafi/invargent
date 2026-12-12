# One implication and a partial example with no prefix

[reduction](Reduction.lean) translates one-letter word equations into
two plain monadic rows. The second row has an empty conclusion. It asks
only for a witness of its premise, as in [round 35](../../../jca/agent-collab/round-35-required-example.md).
The signature needs a constant a and one unary symbol g. It can contain
other constants and unary symbols. [three_sat](Reduction.lean) takes
3-CNF directly. For the numbered output and the work bounds see
[OffsetRun](../OffsetRun/Polynomial.lean).

## Reading a sum

Write |v| for the number of letters above the final constant of v.
The two rows enforce n additions at once. For each i the first witness
supplies Zᵢ and the second supplies Hᵢ and Yᵢ. The result is

    |Yᵢ| = |Zᵢ| + |Hᵢ|.

A group i has 2n+1 ports. Each port has a marker Mᵢⱼ and a copy Rᵢⱼ.
Give each port a distinct positive label tᵢⱼ as described below.
[Rows](Rows.lean) imposes these equations at all ports.

1. When every Rᵢⱼ = Zᵢ, require Mᵢⱼ = a and perform the low tests.
2. Require an example with Mᵢⱼ = g^tᵢⱼ(Hᵢ) and Rᵢⱼ = g^tᵢⱼ(Yᵢ).
   Add the high tests to this example.

The [forward construction](Encode.lean) uses only g and a.
For lengths zᵢ and hᵢ, use the ground values of lengths zᵢ, hᵢ
and zᵢ+hᵢ at Zᵢ, Hᵢ and Yᵢ. Give Mᵢⱼ its own parameter and
apply g to that parameter zᵢ times for Rᵢⱼ.

[Readout](Decode.lean) works on an arbitrary answer. Take a witness of
each premise. Every marker changes root, so it has to be a bare
parameter. That parameter occurs at some Z or R. Otherwise changing it
alone at the low witness breaks the conclusion without affecting the
premise. A monadic pattern changes length by exactly the change at
its parameter.

For a fixed i, put Vᵢ = |Hᵢ| and Uᵢ = |Yᵢ| − |Zᵢ|. The length change
Vᵢ + tᵢⱼ of each marker therefore occurs in one of 2n places.

* It equals the change of some Zₓ.
* It equals Uₓ + tₓᵤ for some group x and some port u of that group.

Two ports j and k must use the same place. Their changes differ,
so both use the second case with the same x.
[Cover](Cover.lean) now uses the fact that the nonzero difference
tᵢⱼ − tᵢₖ uniquely identifies the ordered pair of ports. This gives
x = i and Vᵢ = Uᵢ.

To see why, number all N ports from zero. Give port r the label
1 + r(2N²+1) + r². In a sum of two labels the sum of the squares
stays below the radix 2N²+1. [Sidon](Sidon.lean) recovers both the
sum and the sum of squares from an equality of two such sums.

## From sums to gates

[Gate compilation](Gates.lean) gives every name and gate a group.
For names set Hᵢ = a in the example. Thus |Yᵢ| = |Zᵢ|. For a product
xy = z at gate j, set Zⱼ = Zₓ in the low tests. In the example set
Hⱼ = Yᵧ and Yⱼ = Y_z. Unit, successor and copy use only low tests.
Over a single letter, the resulting length equations recover all words.

## How large must a written answer be?

[Double](Double.lean) starts with length one and doubles n times.
The instance has an answer. [Separation](Separation.lean) proves that
every equation graph presenting any answer has at least 2ⁿ constructor
nodes. This includes graphs with private variables. The size of the
numbered input grows at most as a polynomial of degree eight in n.
For every c,d there is an input of size L for which c(L+1)ᵈ nodes
do not suffice.

The key step is [small_model](../Certificate/Necessary.lean).
Mark every value produced by a constructor in the graph at the low
witness. Replace the first unmarked subtree on each path by a constant.
All graph equations still hold. The low premise also survives because
it only equates variables. Every value now has at most one letter per
written constructor. [Lower](Lower.lean) reads the arithmetic solution
from this smaller witness. It still has to reach 2ⁿ.

## Replay

From the repository root run

```sh
cd lean
lake build JCA.Offsets
lake env lean --stdin <<'LEAN'
import JCA.Offsets
open JCA.Offsets
#eval (List.finRange (count 1)).map (tag (n := 1) 0)
#print axioms three_sat
#print axioms Double.separation
LEAN
```

For one group the labels are 1, 21 and 43. Their three positive
differences are 20, 22 and 42.
