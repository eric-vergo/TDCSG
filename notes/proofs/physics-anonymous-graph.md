# Hidden labels and the first distinguishing degree

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**The same nine vertices work when all assigned states must be distinct.**
Compare $C_{49}$ with $C_7^2$, with the same positive number $h$ of replicas.
Use one matrix $Q=aP_R+bP_C+cP_D$ with rational weights. A hidden permutation
acts simultaneously on both axes. The minimum number of factors in an
injective graph sum also equals the minimum total degree of a separating
invariant polynomial.

| Weights | Injective graph | Invariant polynomial |
| --- | --- | --- |
| $abc=0$ | All tie | All tie |
| $abc\ne0$, $a+b+c\ne0$ | 9 vertices, 16 entries | 16 |
| $abc\ne0$, $a+b+c=0$ | 9 vertices, 17 entries | 17 |

These are [distinct_iff and polynomial_iff](../../TDCSG/Physics/AnonymousGraph.lean)
in `TDCSG.Physics.AnonymousGraph`. The two budgets for graphs are simultaneous.
Even unlimited entries cannot reduce the vertex count to eight. The
[signed constructions](physics-torsion-signed.md) attain both minima.

## Discarding collisions

Give every directed edge $j$ its own rational matrix $Q_j$. Write $O(G)$
for the sum of the products of entries over assignments of states to
vertices, and $I(G)$ for the sum restricted to injections. Two replicas of
the same cell count as different states. Use raw sums for the recurrence
$$
O(G)=I(G)+\sum_{r\ne\bot} I(G/r).
$$
Here $r$ ranges over equivalence relations on the vertices other than
equality. The [partition proof](../../TDCSG/Physics/AnonymousGraphPartition.lean)
groups assignments by their exact equality relation. Quotienting redirects
every edge, keeping loops and repeated factors. Each proper quotient has fewer
vertices. By induction, agreement on all ordinary sums up to a vertex budget
is equivalent to agreement on all injective sums with that budget and the
same edge matrices (`ordinary_iff`). Individual sums can differ.

For a separating colouring, the [minor bound](physics-torsion-graph.md)
gives $7\le\binom r{\lfloor r/2\rfloor}$ and $3r+2\le2|V|$, so
$r\ge5$ and $|V|\ge9$. On nine vertices every proper quotient ties.
Thus [coeff_distinct and gap_distinct](../../TDCSG/Physics/AnonymousGraphNine.lean)
preserve the exact product-minus-cyclic difference, even after applying the
original normalization $(49^2h)^{|E|-|V|}$. With one replica a nonzero
colouring gap now guarantees an assignment of nine distinct cells.

## Averaging a polynomial

[Theorem separates_iff](../../TDCSG/Physics/AnonymousGraphPolynomial.lean)
works for arbitrary rational square matrices on the same finite set $X$.
For a monomial in ordered entries, draw one edge per factor, including
repetitions, and include unused addresses as isolated vertices. Every
injection $X\to X$ is a permutation. Summing the monomial over relabellings
therefore gives exactly the injective sum. By `orbit_sum`, agreement passes
to the permutation sums of all rational polynomials of the given degree.
An invariant is unchanged by averaging. Conversely `graphPoly` represents
any ordinary graph sum by an invariant polynomial of degree at most the
edge count. This comparison requires no independence of graph polynomials
at small dimensions. Related multigraph descriptions appear in
[Thiéry, Proposition 2.1](https://nicolas.thiery.name/Preprints/Thiery.AIG.2000/Thiery.AIG.2000.html)
and [Puny et al.](https://proceedings.mlr.press/v202/puny23a.html).

## Querying a chosen colour

A separate [query experiment](../../TDCSG/Physics/AnonymousGraphQuery.lean)
uses one uniform hidden permutation throughout. Each query chooses a colour
and two addresses after seeing all earlier replies. An exact reply is zero
or $m=1/(49h)$. Fixing a transcript fixes every query on that branch.
Each requested answer has an indicator affine in the entry on $\{0,m\}$.
Expanding their product over subsets reduces the transcript probability to
coloured injective sums. By `transcript_eq`, every transcript ties through
fifteen queries.

At sixteen, `probability_gap` gives a fixed list of coloured queries with
different probabilities of receiving $m$ every time. Indeed summing those
probabilities over address assignments on the doubling graph and multiplying
by $m^{16}$ recovers the ordinary sum (`all_hits`). A probability gap alone
does not give a decoder guaranteed correct on every permutation.

**A common transcript, written argument.** For a deterministic policy
follow the branch giving $m$ for identical addresses and zero otherwise.
Each nonloop pair on this fixed branch has unconditional hit probability
$q=(49h-1)/(2401h-1)$ under either uniformly relabelled table. A first
departure requires at least one of these hits. For $t$ queries the
branch thus has probability at least $1-tq$ on both tables. This
is positive for $t\le49$. With equal prior probabilities, even the
best decoder must make an error with probability at least $(1-tq)/2$.
The same bound holds after conditioning on independent random coins
used by the policy and decoder. At sixteen queries success is at most
$(1+16q)/2<65/98<2/3$. The [independent review](referee-report-tensor-cost.md)
gives the equivalent total variation bound.

**Open extension.** For exact queries of the mixed entry, test whether
sixteen always suffice when $abc\ne0$, even at zero total weight.
Try expanding response indicators in the constant, the three colour hits
and equality of cells. The last term can leave independent replicas.
For the upper bound test whether recording a nonzero reply retains the
all-ones gap after removing the same-cell correction.

## Replay

The [checks](../../scripts/physics/AnonymousGraph.lean) include a collision,
a loop with parallel edges, replication, signed cancellation, an absent
colour and an arbitrary adaptive branch.

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Physics.AnonymousGraph
lake env lean scripts/physics/AnonymousGraph.lean
```
