# Recovering mixture weights from graph gaps

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

**Three gaps identify the unordered nonzero rational weights, even at zero
total.** Use the same unknown weights on the two calibrated order-49 tables
and subtract the cyclic reading from the product reading. Each reading is
the normalized shared-index contraction of the indicated graph. The
replica count is common and positive. The comparison uses both tables.
[Lean theorem](../../TDCSG/Physics/MixtureRecovery.lean)

Write $p=abc$, $s=a+b+c$, $E=a^2+b^2+c^2$ and $t=ab+bc+ca$.

| Graph | Factors | Gap |
| --- | ---: | ---: |
| Doubling graph | 16 | $84p^5s$ |
| One extra column edge | 17 | $4116p^5E$ |
| One extra row edge | 17 | $4116p^5t$ |
| One extra row and one extra difference edge | 18 | $605052p^6$ |

Use the first, second and fourth rows. The last gives $|p|$ by the
positive sixth root. The sign of the column gap gives the sign of $p$,
since $E>0$. Divide the base and column gaps by their known constants
and $p^5$ to obtain $s$ and $E$. Then $t=(s^2-E)/2$. The weights are
the roots with multiplicity of $X^3-sX^2+tX-p$.
`sameWeights_iff` checks the recovery using elementary factorization
and includes repeated weights. If both candidates are known to have
zero total, the column and joint readings suffice.

## Why the joint repetition has this gap

The [six-colouring calculation](physics-fixed-edge.md) gives one
contributing colouring per global permutation of the original colours.
The more general `repeat_gap` takes any surjective map from the new edge
set onto the original sixteen edges and copies the endpoints along that
map. Reduce to one replica using `gap_unit`. Different colours on copies
of an edge force the two endpoint cells to coincide. The original wiring
has nine vertices and no loops. By the
[nine-vertex result](physics-anonymous-graph.md), discarding coincident
states preserves the coefficient, so a colouring with such a conflict
has zero coefficient.

A consistent repetition leaves the compatible assignments unchanged.
Each extra factor multiplies the normalization by the state count and
the nonzero entry by the inverse fibre size. Their ratio is 49. For the
joint graph the surviving colourings have six edges of every colour,
hence each contributes $42\cdot49^2p^6$. Summing the six contributions
gives the stated constant.
[Repetition proof](../../TDCSG/Physics/MixtureRecoveryRepeat.lean)

## Exact scope of the single repetitions

All sixteen single repeats give only the column and row readings in the
table. At $s\ne0$, adding twice the normalized row gap to the normalized
column gap gives $p^5s^2$. Dividing by the normalized base gives $s$.
The odd fifth power recovers $p$ and the column yields $E$. At $s=0$
the same data reduce exactly to $K=p^5E$. For two nonzero-product
rational mixtures, equality of all the original readings in this case
means both totals vanish and their values of $K$ agree.
[Exact criterion](../../TDCSG/Physics/MixtureRecoveryBase.lean)

The remaining rational collision question is equality of the binary form
$$
-2[ab(a+b)]^5(a^2+ab+b^2)
$$
away from permutations. Over the reals the scalar polynomial has
distinct unordered triples $(1,1,-2)$ and $\lambda(1,2,-3)$ with
$\lambda=567^{-1/17}$ giving the same $K$. A rational collision for the
entire original set of readings remains unresolved. The binary form has
repeated factors, so the nonzero-discriminant hypothesis in the
representation result of Stewart and Xiao is unavailable here.
[On the representation of integers by binary forms](https://arxiv.org/abs/1605.03427)

There is also a degree bound on new polynomial data at zero total.
In a seventeen-edge graph, `TorsionSigned.five` forces the counts of
any nonzero coefficient to be $(7,5,5)$ or $(6,6,5)$ up to order. The
six colour permutations preserve the coefficient. Averaging the weight
products over those permutations gives $p^5E/3$ or $p^5t/3$,
respectively, and $t=-E/2$ at zero total. Thus every such gap is a scalar
multiple of $K$. At degree sixteen all gaps vanish at zero total, and at
lower degree all weights tie. In Lean, [the graph factorization](physics-single-repeat.md)
gives the exact separation cost for any pair with first product
nonzero. A distinct unordered rational pair at the same nonzero $K$
would require eighteen entries. Finding such a pair remains open.

The rational controls below show three ways to lose information. Each
pair ties on the retained graph gaps and has different unordered weights.

| Retained gaps | Weight triples |
| --- | --- |
| Base and row | $(2,2,-1)$ and $(-2,-2,1)$ |
| Column and joint | $(1,2,3)$ and $(-1,-2,3)$ |
| Base and joint | $(1,6,6)$ and $(2,2,9)$ |

The [replay](../../scripts/physics/MixtureRecovery.lean) checks these controls and
the zero-total three-gap reading $(0,-790272,38723328)$ at $(1,1,-2)$
with three replicas. The repetition proof uses the vertex bound from
anonymous graph readings. For exact mixed-entry queries, the next test is
whether one can track the distinction between equal cells and equal
microscopic states when several replicas share a cell.

```sh
export GIT_ALLOW_PROTOCOL=file
export LEAN_NUM_THREADS=2
lake build TDCSG.Physics.MixtureRecovery
lake env lean scripts/physics/MixtureRecovery.lean
```
