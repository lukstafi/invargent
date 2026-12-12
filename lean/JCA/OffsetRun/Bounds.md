# How much total length do the labels need?

[The compiler guide](README.md) describes the two rows. Open
`JCA.OffsetRun` for the declarations below.

Let T be the sum of all labels in a family of n groups. The two rules
below quantify over arbitrary integer translates. Under
[Coverage.Covers](Necessity.lean), the n auxiliary values are independent
of the n origins. Under [Coupled.Fits](CoupledCover.lean), every
auxiliary hit is an origin. The table assumes positive labels and n > 0.

| Coverage rule | Minimum ports per group | Best order of T at minimum | Best order with extra ports |
| --- | ---: | ---: | ---: |
| Independent | 2n+1 | Θ(n⁵) | 3n+1 gives Θ(n⁴) |
| Coupled | n+1 | Θ(n⁵) | 2n+1 gives Θ(n⁴) |

These optimality theorems concern the two stated coverage rules. They
leave open other ways of recovering lengths, and the minimum port count
at which fourth-degree weight becomes possible.

## Minimum ports

[Coverage.minimal](Necessity.lean) places each port
at a separate available location when there are at most 2n ports.
At 2n+1 ports a single collision at a wrong location suffices to do the
same. [Coverage.exact](Tight.lean) thus characterizes independent
coverage by [Fresh](../Offsets/Cover.lean). Nonzero differences within
any one group identify both the group and the two ordered ports.

[Coverage.sharp](Tight.lean) gives the lower bound n⁵ + n² ≤ 2T.
[The proof](Optimal.lean) takes n ports against another n ports in every
group. Their n³ distinct positive distances sum to at least the
triangular number at n³. Each endpoint contributes at most n times.
[Short.label](Modular.lean) achieves fifth-degree total weight using

    1 + 2p² j + (j (i(4n+1)+j) mod p²)

with j starting at zero and p the first prime above 2n+1. The high digit
recovers a nonzero difference smaller than p. [Cancellation](Cancellation.lean) modulo p² recovers
the group and the sum of the two ports.

[Coupled.minimal](CoupledProject.lean) reduces the required number
of ports when origins can serve as auxiliary values.
[Coupled.fits_minimum](CoupledMinimum.lean) uses the same modular labels
at ports 1 through n+1, subtracting one to reserve the zero point.
[Coupled.fifth](CoupledOptimal.lean) gives n⁵ ≤ 486T. To see the link
with the independent case, put m = ⌊n/2⌋. Use m rows as translated
groups and m origins as free auxiliary values. If n is odd, the spare
row covers the one extra port. This leaves exactly 2m+1 ports.

## Arbitrary ports

[Coverage.lower](Universal.lean) proves n⁴ ≤ 32T
even with repeated and zero labels. Here is the counting step for n ≥ 6.
Call a label short when it is less than r = ⌈n²/8⌉. At most ⌊n/2⌋ rows
can have fewer than ⌈n/2⌉ long occurrences. Otherwise choose such a
row with the fewest distinct short labels, say M. Every other
candidate offers at least M distinct short values.

Pair each of A uncovered short values with those M values. There are
AM pairs but fewer than 2r possible signed differences.
[Averaging](Frequency.lean) gives a translation hitting at least AM/(2r) values.
[Repeated placement](Greedy.lean) across ⌊n/2⌋ rows leaves at most ⌊n/2⌋+1 short labels. The free
auxiliary slots suffice for those and the long labels of the target.
This [wrong-origin cover](Sparse.lean) contradicts the hypothesis.
[Heavy](Heavy.lean) counts the remaining rows.
For smaller n the existence of a label at least n in each row suffices.

[Curve.optimal](Quartic.lean) attains T ≤ 8224n⁴ with 3n+1 ports.
Each wrong translate covers at most two labels and each independent
auxiliary value at most one. [Coupled.optimal](CoupledOptimal.lean)
gives n⁴ ≤ 2592T and constructs a positive family with T ≤ 4632n⁴.
The lower bound again reserves half the rows to simulate free auxiliaries.

## Finding the prime

[Primes.interval](Prime.lean) proves a prime exists in (b, 64b] for b > 0.
The proof uses [Pascal identities](Pascal.lean) to bound the least common
multiple L of an initial interval. The [lower](Lcm.lean) and
[upper](Halving.lean) estimates give 2^(32b) ≤ L(64b) and L(b) ≤ 2^(3b).
Without a prime in that interval, removing up to six factors would give
L(64b) ≤ L(b)^7, a contradiction. [Primes.search](Search.lean) uses
a bounded trial division scan with at most `63b(5(64b+1)+6)+4` ticks.
