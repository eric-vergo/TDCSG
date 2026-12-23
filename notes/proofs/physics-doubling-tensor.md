# Root counts from closed addition chains

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Sixteen entries are necessary and sufficient at seven.** On the two
abelian groups of order 49 the normalized readings of the coloured
construction are 7 and 49. A supported relation modulo seven without
an integral lift costs at least sixteen forest edges. The
[graph reduction](physics-torsion-graph.md) proves in Lean that every
distinguishing graph supplies such a relation within its edge budget.
This minimum allows coincident assignments. Extra tagged registers
and other detector operations fall outside the argument.

## Upper bound in Lean

[DoublingTensor](../../TDCSG/Physics/DoublingTensor.lean) uses $k=n+1$
additions starting from $a_0=1$. A star addition chain has
$a_{i+1}=a_i+a_{j(i)}$ with $j(i)\le i$. Stop at $a_k=m+1$ and identify
the output with the initial label. The indices at each step are
a diagonal cell $D_i$, an anchor $X_i$ and an output $U_i$.
Join the anchors in a row star and the diagonal cells in a difference
star. The four other entries at step $i$ are

| Colour | Endpoints |
| --- | --- |
| Row | $D_i,U_i$ |
| Column | $D_i,X_i$ |
| Column | $D_{i+1},U_i$, with $D_k=D_0$ |
| Difference | $X_{j(i)},U_i$ |

Thus `sizes` gives $3k$ vertices and $6k-2$ edges. All are loopless.
For $k=1$ the same two vertices carry both a row and a column edge.
The count is then one. A zero-step cycle has no first displacement.

Use the [table labels](../../TDCSG/Physics/Tetrahedron.lean), including
$-r+c$ in that order. Write $r$ for the anchor row, $t$ for the diagonal
difference, and $r+s_i$ for the diagonal row. The diagonal column is
$r+s_i+t$. Equating the last pair of differences gives
$s_{i+1}=s_i+s_{j(i)}$ by cancellation, even in a noncommutative group.
Consequently $s_i=a_i d$ for $d=s_0$, and closure is precisely $md=0$.

The equivalence `solutions` has free parameters $r,t,d$ and one replica
per vertex. The theorem `solutions_displacement` identifies $d$ as the
right offset. For group size $q$ and positive replica count $h$,
`contraction_eq` cancels the factors
$$
(q^2 h)^{3k-2}\,q^2 h^{3k}\,(qh)^{-(6k-2)}=1.
$$
The remaining count includes zero and all elements of order dividing
$m$. With no replica, the sum is zero.

In [DoublingChain](../../TDCSG/Physics/DoublingChain.lean),
`logarithmic` constructs a graph for every $m>0$ using at most
$12\lfloor\log_2(m+1)\rfloor-2$ entries by doubling and adding one.
The theorem `doubling_minimal` is sharp within closed star chains for
$m=2^k-1$ since $a_k\le2^k$. In particular `seven_eq` agrees on group
tables with [the original contraction](../../TDCSG/Physics/TorsionCost.lean).
Four doublings count fifteenth roots, giving 5 and 25 on the order-25
pair. The chain $1,2,3,6,12$ gives 11 and 121 on the order-121 pair
with the same 22 entries.

## Lower bound in Lean

For three partitions on $v$ vertices, label the blocks by finite sets of
sizes $a,b,c$, with $c$ the largest. A relation has integer weights whose
sum in each block vanishes modulo a prime $p$. A lift replaces the
weights by congruent integers with every block sum zero.
[DoublingMinorSupport](../../TDCSG/Physics/DoublingMinorSupport.lean)
defines `Obstruction` by failure of such a lift.

Choose one representative per block of the third partition. Subtract its
equation from each equation of that block. The remaining matrix pairs
directed incidences in the first two partitions. A lift for this matrix
would lift the original relation by subtracting each third-block sum
from its representative. Representative rows are zero.

* [DoublingMinorLift](../../TDCSG/Physics/DoublingMinorLift.lean),
  `bad_minor`. For any integer matrix, failure to lift forces a nonzero
  minor divisible by $p$. Indeed, let $D$ be a maximal nonsingular
  minor's determinant and write $yM=pw$. Border the minor by $w$ and
  any new column. Expansion in the added row gives zero by maximality.
  Expansion in the added column gives $Dw$ as an integral combination
  of rows, with the same coefficients for every column. If $D$ is
  invertible modulo $p$, Bézout gives an integral lift of $y$.
* [DoublingMinor](../../TDCSG/Physics/DoublingMinor.lean),
  `incidence_bound`, `mixed_bound`, `two_missing`.
  An incidence minor has determinant of magnitude at most one by
  expansion along a sparse row or by zero row sums. Expand the paired
  determinant multilinearly in the rows. Every term is an incidence
  minor. With $s$ selected columns on the left, exactly $s$ rows must
  choose the left summand for a term to survive. A nonsingular minor
  omits a column on each side because each whole block kills constants.
* The conclusions `rank_witness` and `cost_pow` give, for some $r$,
  $r\le v-c$, $r+2\le a+b$ and
  $p\le\binom r{\lfloor r/2\rfloor}\le2^{\lfloor e/3\rfloor}$
  whenever $e\ge3v-a-b-c$. The latter threshold is the sum of the
  three forest costs.

For $p=7$, orders $r\le4$ give at most six, so `seven_cost` forces
$v\ge9$ and $e\ge15$. On the nonzero support each block has size at
least two. At fifteen edges only ten points with all pairs or nine
points with one triple and three pairs per partition survive.
[DoublingMinorSeven](../../TDCSG/Physics/DoublingMinorSeven.lean),
`sixteen`, rules out both. Signed representatives in $[-3,3]$ cancel
on every pair. To balance one triple, if necessary replace the pair
$\pm1$ by $\mp6$ or $\pm3$ by $\mp4$ throughout. Lean checks these three
choices for every residue triple of sum zero modulo seven. Each other
triple has the same sum, the total over all vertices.

## Replay and next test

The [upper checks](../../scripts/physics/DoublingTensor.lean) include a dihedral
group of order six, empty replicas and steps one through five.
The [lower checks](../../scripts/physics/DoublingMinor.lean) exhibit a sharp
nine-vertex obstruction. Both scripts inspect axioms.

```sh
lake build TDCSG.Physics.DoublingChain TDCSG.Physics.DoublingMinorSeven
lake env lean scripts/physics/DoublingTensor.lean
lake env lean scripts/physics/DoublingMinor.lean
```

At eleven, test whether fewer than 22 entries distinguish the
order-121 pair. A separate transfer test for memory and erasure is
whether identifying two labels preserves the observable, as it does here
when closing the chain.
