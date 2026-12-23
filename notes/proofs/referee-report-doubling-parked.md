# Independent review of tensor cost and parked spin

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The sixteen-entry minimum at seven holds for the stated shared-index graph
model. The upper bound and the forest lower bound are proved in Lean. The
reduction from graph counts to a supported relation is a written argument
checked below. The full-register spin classification is proved in Lean for
right order two under the strict register hypotheses.

## Tensor cost

`DoublingTensor.solutions` and `contraction_eq` work for finite `AddGroup`,
with a nonempty finite replica type in the count theorem. In additive
notation the difference is $-r+c$, and the row offset is $-r_a+r_i$ for
anchor row $r_a$ and current row $r_i$. The difference equality at each step
cancels the common right suffix and yields $s_{i+1}=s_i+s_{j(i)}$ in that
order. All offsets are powers of one element in multiplicative notation, so
closing the chain imposes precisely the requested torsion condition. For
$k=n+1$ additions, the $3k$ indices include one free replica each. With
group size $q$ and replica count $h>0$, the count carries factors
$q^2h^{3k}$ from the free parameters and $(qh)^{-(6k-2)}$ from the entries. The
prefactor $(q^2h)^{3k-2}$ cancels both. A single-step chain is loopless and
can have two colours on the same pair of indices. A chain for exponent zero
is impossible, and an empty replica type gives a zero sum. `logarithmic`
covers every positive exponent. `doubling_minimal` compares closed star
chains for a fixed Mersenne exponent.

`DoublingMinor.bad_minor` extracts a nonzero minor divisible by $p$ from an
integral lifting failure. `rank_witness` and `cost_pow` require surjective
labels for the last partition, and the forest-cost estimate puts the largest
partition last. `sixteen` also requires surjectivity on the other two
partitions and every coefficient nonzero modulo seven. With fifteen edges
the supported partitions must consist of pairs or pairs and one triple.
Choosing signed representatives that balance one triple balances all pairs.
The total then forces balance in each other triple. The nine-vertex witness
in the replay attains sixteen, matching the sixteen entries of `doubling 2`.

For the written reduction, include a component variable for each colour at
every vertex, including colour-isolated vertices. The vertex relation is row
minus column plus difference equals zero. It gives a bijection between
satisfying cell assignments and the kernel of the vertex-by-component matrix
after the column sign change. Both groups have order $p^2$, so entry and
replica factors are common for equal positive replica counts. Unit row and
column operations modulo $p^2$ give an identity block of size $r$ and a
residual $pB$, and their reductions give an identity block and zero modulo
$p$. If the residual has rank $s$ after removing the factor $p$, kernel
counts with $d$ columns are $p^{2(d-r)-s}$ on the cyclic group and
$p^{2(d-r)}$ on the elementary abelian group. A difference forces $s>0$, so
some left mod-$p$ relation fails to lift modulo $p^2$ and therefore over the
integers. The reverse implication for an arbitrary matrix can fail, as the
one-entry matrix $[p^2]$ shows. Restrict the relation to its mod-$p$ support
and use the original components intersected with the support as blocks. An
integer lift there would extend by zero. A monochromatic component with $j$
supported vertices uses at least $j-1$ original edges even if it connects
them through additional vertices, so the three forest costs sum to at most
the original edge count. This covers loops and repeated edges in the
lower-bound argument. Formalizing this graph-to-support implication remains
the gap. Distinguishing the order-121 pair with twenty-one entries remains
open here. [Written
reduction](physics-hexagon-tensor.md#why-smaller-graphs-tie)

## Parked spin

`ParkedSpin.Register` supplies one entering and one exiting edge of the
marked arc, strict left membership of the main sites, no right rim contacts
on those sites and strict left exit of all parked images. The half-turn
preserves their strict right membership. Thus positions are distinct and
both generators preserve the enlarged register. Direct evaluation of
$BAB^{-1}$ sends the entering main site outside the left disk and the
exiting parked site inside. The word evaluator uses functional composition,
with the rightmost factor acting first. A transported full-turn test pulls
back membership, and composing the two resulting signs takes their symmetric
difference. Conjugation transports the scalar negation because the spin
lifts commute with it. The argument generates all pairs by left shifts and
exchanges. When $N$ is odd the main mask supplies an odd generator.

For even $N$, the first spin line gives a phase at each site. The full
product of phases multiplies under composition because the intermediate
sites are permuted. The left generator has product and positional sign both
$-1$. The right generator has product and sign both $(-1)^k$ for $k$
exchanges. The relation persists under inverses, so `even_of_realizes`
applies to arbitrary signed words with globally trivial plane action. The
construction in `realizes_by_left_tests` acts on the whole two-component
fibre. In particular at even order observing a proper subset can hide the
parity restriction, since an odd prescribed support on that subset can be
extended by one omitted site. This transfer depends on allowing the omitted
fibre's sign to vary. The result leaves the permutation group itself open.
[Spin guide](physics-parked-spin.md)

## Verification

```sh
export LEAN_NUM_THREADS=2
lake build TDCSG.Physics.DoublingChain TDCSG.Physics.DoublingMinorSeven TDCSG.Physics.ParkedSpin
lake env lean scripts/physics/DoublingTensor.lean
lake env lean scripts/physics/DoublingMinor.lean
lake env lean scripts/physics/ParkedSpin.lean
```

All passed. A fresh scratch file importing `TDCSG.Physics` with Mathlib's
dihedral group also passed. It checked that exponent two gives six roots on
the dihedral group of order eight with two replicas, exponent zero admits no
chain, and a strict radius-two register at $N=2,k=1$ realizes a main/parked
pair but no parked singleton. The replay and scratch axiom checks reported
only `propext`, `Classical.choice` and `Quot.sound`, with subsets on some
declarations. The physics umbrella publicly imports all three build targets.
