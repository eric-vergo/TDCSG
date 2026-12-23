# How many logical dimensions fit on a disk orbit?

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

**A single orbit supports arbitrarily large exact one-erasure codes
if and only if it is infinite.** The two disks may differ in both order and
radius. On every infinite orbit the least register width
for logical dimension $k\ge2$ is $2k$ qubits, using $8k$ distinct points.
For two order-five disks from zero, dimension eight first fits at
$\sqrt{6-\sqrt5}$, while unlimited capacity begins at
$\sqrt{3+\varphi}$, where $\varphi=(1+\sqrt5)/2$. With the seed free,
replacing one fifth turn by a half turn doubles the first radius for
an infinite orbit.

[Register](../../TDCSG/Tensor/CapacitySynthesisBasic.lean) ·
[Half turns](../../TDCSG/Tensor/CapacitySynthesisMixed.lean) ·
[Orbit theorems](../../TDCSG/Tensor/CapacitySynthesis.lean) ·
[Public checks](../../scripts/tensor/CapacitySynthesis.lean) ·
[Independent review and kernel replay](referee-report-capacity-synthesis.md)

## What the register costs

Fix the centers $-1,1$ and use closed disks. From a set $S$ of
available sites choose $4m$ distinct points and label them in $m$
groups of two links. Each link has two differently labelled endpoints.
An open half-plane must select one endpoint per link. In each group
write one if the selected labels differ and zero otherwise. Reversing
both choices in a group preserves its bit.

A register has **one basis state per binary word**. In `Encodes`,
each of the $k$ orthonormal columns may have arbitrary complex
amplitudes on any words obtainable this way. A repeated word carries
no extra index. The same encoder must recover every logical matrix
unit after any one qubit is erased. The [decoding isometry](../../TDCSG/Tiling/DistanceRecovery.lean)
can depend on its disclosed location. The disks supply sites. The
grouping, lines, coherent preparation and decoder are external choices.
No gate implementation follows from the orbit result.

1. **Necessity.** The [covering walk](cut-discrepancy.md) contains
   every realizable partition word, even if only a few are occupied.
   In a half turn of the line direction each link changes preference
   once. Ordering these events, breaking ties, gives two flips per
   bit. Orient each occurrence by its departing bit. The
   [switch bound](switch-code.md) for $k\ge3$ and the
   [three-qubit obstruction](spin-flip.md) for $k=2$ give
   $2k\le m$. This argument in `Encodes.width` needs no injectivity.
   With distinct sites, `Fits.sites` gives $8k\le |S|$.
2. **Attainment.** A bank chooses $2m$ links before the walk.
   Pair links according to the two visits to each bit and label their
   endpoints for the starting mask. For the code, flip all bits in
   order twice from zero. For $0\le j<k$ use the equal superposition of
   the prefix of $2j$ ones followed by zeros and its complement.
   The $2k$ occupied words have no single-bit neighbors and give equal
   weights to both values of each bit in each column. The erased
   off-diagonal matrix units compress to zero and each diagonal unit
   to half the identity. See [the interval code](../../TDCSG/Tiling/PatternCapacity.lean)
   and `Bank.fits`. The bound fails for $k=1$.

At the [finite switch](movable-plate.md) the zero orbit grows from at most
nine sites to 71. The former cannot fit a qubit. The latter allows at
most seventeen groups, so dimension nine still fails. A bank of 32
links uses 64 points and realizes every width-sixteen walk. Thus eight
logical dimensions, or three logical qubits, fit. By monotonicity
$\sqrt{6-\sqrt5}$ is the first radius for **each** $2\le k\le8$,
even at minimum width (`zero_minimal_iff`, `zero_iff`, `zero_at_iff`).
At width seventeen [a retracing walk](movable-cut.md) fits but 34 distinct
rows cannot. The number of available sites alone misses this distinction.

## From one infinite orbit to all walks

An infinite orbit visits the overlap infinitely often. For common
radii see [`infinite_inter_overlap`](../../TDCSG/Supercritical/Domains.lean).
For unequal radii an [injective path](../../TDCSG/CriticalRadius/OrbitDimensionRay.lean)
of single-center blocks has all its later vertices there. One generator
has order greater than two. Apply it once to the infinite set of overlap
points. The [two-copy sweep](orbit-sweep.md) extracts $2m$ links whose
endpoints reverse sides one link at a time under strict affine cuts.
This works even when the input set is collinear.

Each grouping by visits now has exactly its walk's menu. Fixed
witnesses and menu equality persist under sufficiently small independent
perturbations of the labelled points. Orbit membership itself need not
persist. One bank per width suffices, with independent offsets for the
lines. There is no bound here on word lengths for reaching the points
or on the precision required. Conversely the site bound excludes
unlimited capacity on a finite orbit. This proves `banks_iff`,
`fits_iff` and `unlimited_iff`.

At fixed common radius $r$, even allowing a different seed for each
requested dimension forces an infinite group. A finite group bounds
every orbit by its order. Conversely [compactness and local stability](../../TDCSG/Supercritical/Stability.lean)
give one infinite orbit, which meets the overlap inside the open union.
For orders $a,b\ge2$ and $N=\operatorname{lcm}(a,b)$ the exact criterion is

$$
 N\notin\{1,2,3,4,6\},\qquad r\ge R_{a,b}=\mathrm{firstRadius}(a,b).
$$

See `varying_iff_group`, `common_iff` and the
[crystallographic obstruction](../../TDCSG/Finiteness.lean).
For admissible orders (both at least three and $N$ outside the list)
[the seed threshold](../../TDCSG/CriticalRadius/FixedLens.lean)
applies pointwise. Requiring every seed replaces $R_{a,b}$ by
`superRadius` on either union and `overlapSuperRadius` on the overlap,
including the endpoints. At order ten the latter is $\sqrt{34-14\sqrt5}$
while the former is two (`ten_gap`).

## A half turn doubles the first radius

For admissible $(n,n)$ we have
$$
R_{2,n}=R_{n,2}=2R_{n,n}.
$$
More precisely, give the half-turn disk radius $h\ge0$ and the other
disk radius $2s$. Whenever $4s^2\le h^2+4$, either mixed group is
infinite exactly when the equal-order group at radius $s$ is infinite.
The forward implication holds for *any* $h$. Compare the mixed-order
upper bound by a different construction in
[Hearn et al., Bridges 2023, pp. 31–32](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=4).
The proofs of `halfTurn_lower`, `halfTurn_groups` and `first_halfTurn`
use only the following signed representation and the orbit results above.

Put the $n$-turn at $c=1$ or $-1$ and the half turn at $-c$.
Write $F(z)=c(2z-1)$. The half turn exchanges $F(z)$ and $F(-z)$
where legal. The $n$-turn at $F(z)$ acts as the right turn at $z$,
since $|F(z)-c|=2|z-1|$. At $F(-z)$ it acts as the left turn at $z$
with the minus sign retained. Thus a finite equal-order orbit $O$
gives a preserved set $F(O)\cup F(-O)$ of size at most $2|O|$.
Every mixed seed has this form for some equal-order seed. A uniform
finite orbit bound implies group finiteness.

Conversely start an infinite equal-order orbit in the overlap.
Keep the positive representative for points in the original right
disk and the negative one for points in the left. Whenever both are
needed, adding
$|z\pm1|^2\le s^2$ gives $|z|^2\le s^2-1$. Hence
$|F(z)+c|=2|z|\le h$ and the sign switch is legal. Each disk turn
preserves its own disk, so this rule propagates along the orbit.
A finite mixed orbit could cover only finitely many signed preimages.
The common-radius case takes $h=2s$. At $(2,5)$ the seed $-1=F(0)$
already works at $2\sqrt{3+\varphi}$, while a
[two-point obstruction](../../TDCSG/Supercritical/Obstructions.lean)
survives in the open union at every positive radius.

## How many seeds work below onset?

Fix noncrystallographic $a,b\ge2$, $R=R_{a,b}$ and
$d=1/(\varphi(N)/2-1)$, now using Euler's totient $\varphi(N)$.
Consider seeds for which the strict orbit at $R$ has unlimited capacity
and for every $m>0$ some $0<s_m<R$ supplies a bank of width $m$.
**After deleting any countable union of circles this set still has
$d$-dimensional Hausdorff measure at least $1/(2N)$.**

The [arithmetic estimate](../../TDCSG/CriticalRadius/OrbitDimension.lean)
on the closure of an infinite orbit gives that much measure on seeds
whose closed and strict orbits coincide and are infinite. Each finite
bank there uses only finitely many strict paths. Take the maximum of
their required smaller radii, then raise it slightly while staying
below $R$. This proves `first_measure`. Every such smaller orbit is
finite. At fixed $s<R$ even changing the seed cannot supply all widths.
The order of these quantifiers is essential.

## Which other records survive?

The following comparisons use separate observations. They suggest
three tests, all open here.

1. **Rank and coherence.** A line reading row $u$ gives rank
   $4^{d_H(u,w)}$ for one unknown tensor term $w$. The
   [gap test](rank-gaps.md) starts the walk at the first observed row
   of a nonempty read list and takes the reads in cyclic order. Draw
   one directed edge per bit from the gap containing its first flip
   to the gap containing its second. Unique recovery is equivalent to
   the absence of a nonzero circulation of total zero with values
   in $\{-1,0,1\}$. At width five the walk `0120342134` from zero
   [uses four reads and protects a qubit](referee-report-rank-code.md).
   The interval walk needs five reads. At width three the
   [six-word encoder](spin-flip-example.md) gives worst-site Bell
   overlap $(2+\sqrt3)/4$ with disclosed loss. Can a width-six walk
   protect a qutrit exactly and save a rank read?
2. **Symbolic reconstruction.** For $2m$ distinct rows, recover a
   cyclic order with one flip per step and two per bit before asking
   for increasing mechanical phases. On such a walk the [arc test](arc-test.md) succeeds
   exactly when some column mask admits strictly positive row weights
   of total one giving equal column means. Lay out the rows as sectors
   of those lengths. Each bit occupies one arc of the common length,
   and irrational slopes close to that length allow integer taps.
   The twelve-row obstruction passes all pair reversals.
   On the separate [smooth rim](rim-scale.md) take common order
   $n>0$ and $0<h\le10^{-4}$. The $m>0$ known word times in $c$ runs
   have strict separation numbers $8^c7^{m-c}$ at $3h/4$ and
   $2^c9^m$ at $h/8$. At the coarser tolerance read the side and
   two incident large-stay flags. At the finer tolerance read the
   side and both ternary marks. A gap frees a side parity.
   Test a single undisclosed
   omission by enumerating all placements of the missing transition
   before comparing completed cyclic orders or rim records.
3. **Arithmetic and precision.** Above $1.623576155884372$ at order
   seven, [four disk words](cubic-torus.md) realize a torus rotation
   with rational jump rank three on every infinite subsequence of
   marks. In the separate [base-512 sample problem](sample-distance.md),
   zero-constant inputs through degree eight over $\mathbb Q(\zeta_3)$
   have distance twelve in 24 complex samples. Any thirteen suffice
   and five unknown replacements allow unique recovery. For
   [three translated probes](triangle-filter.md) of fixed strict-triangle
   magnitudes at unit signal mass, the sharp uniform peak exponent is
   $1/2$ over placements with at least two sites and $2/3$ for independent
   integer addresses. For a specified sevenfold tile, how many marked
   jumps certify two integer-independent offsets, and what observation
   precision would distinguish them from a bounded integer relation?
