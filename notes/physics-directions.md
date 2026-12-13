# Questions after the disk experiments

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../LICENSE)

These are proposed tests following [the paper](physics.md). The most
promising route toward the algebraicity question is to combine the
order-seven centered walks with a quantitative study of localization.
The code questions admit independent finite checks.

## 1. Which patches does the dynamics select?

Above the fivefold threshold, [every finite cyclotomic pattern](proofs/physics-cloud.md)
occurs after sufficient contraction. The next test should therefore
fix a selection rule before viewing any patch. At the critical radius,
take points on a specified word ball, retain their unique weight-zero
labels and record the internal radius, edge multiplicities and least
strict test cost for each difference. Compare equal scales at increasing
depth against the unmatched fan X. A candidate rule must explain
why it chooses between overlapping A and B. To identify a particular
photographed patch would also require a calibrated scale, origin and
seed, or independent word data.

For eight and twelve directions start with the
[finite-window bounds](proofs/physics-lattice.md). Construct the actual
orbit lifts and identify their translation ideals before predicting
acceptance windows. At seven the extra internal dimension makes a single
complex conjugate insufficient.

## 2. Can visibility be quantified?

The [record argument](proofs/physics-exterior.md) counts exposed circles,
while [the fan example](proofs/physics-hidden.md) hides an entire final
edge. For a prefix with test centers of norm at most $L$, a record
of norm $L+\eta$ has slack at least $\eta$ at the outward contact.
Moving on its circle by chord distance less than $\eta$ keeps the
previous tests strict by the triangle inequality. This written estimate
suggests summing visible arc lengths over records. Distinguish arcs at
the instant of exposure from jumps of a single completed word. Track
the latter by recording the affine formulas on both adjacent branches
and canceling a wall only when those formulas coincide there.

For the original interior dynamics, minimize the length of a returning
word whose validity region fits in a given ball about a critical seed.
The [three-path argument](proofs/physics-boundary.md) reduces this to
the enclosing radius of reachable centers and the lengths of the paths
that expose them. At order seven seek three contacts on an infinite
orbit at the true endpoint, or a uniform scaled model disk there.
The [centered certificate](proofs/physics-seven.md) supplies the second
structure at an upper bound. A limiting argument must keep the scale
nonzero and recover a physical group element on the whole model disk.
Convergence of points alone does neither.

## 3. How much placement is recoverable?

The labelled wire entropies determine undirected multiplicities. Given
also the family of projection thresholds and directions, reconstruct
the ends of each crossing interval before integrating. Collisions of
projected sites and zero-length edges are useful controls. Compare
the resulting coordinates with those obtained by measuring only
integrated values on selected subwindows. In the second problem the
available distances can form a flexible graph.

For error bounds, try a family of actual finite orbit approximations
satisfying both a norm tolerance and the divisible entry condition in
[the tensor comparison](orbit-tensors.md). Check that the lower-bound
factor stays positive uniformly in depth. An individual exact complex
rank cannot certify this. See also the
[direct sum obstruction](proofs/tensor-spectral.md).

## 4. How does the memory fail?

The [unequal-block proof](proofs/physics-code.md) gives the sharp
threshold and a finite histogram formula for optimal recovery. Derive
a recurrence for the entire histogram overlap after inflation. Interior
witnesses parse uniquely, but the two ends of a general window can fall
inside blocks. Include these partial blocks as states. Verify the
recurrence first at the initial leaking lengths $4,6,10,16,26,42$.
Then test two separated losses of prescribed total length, recording
both histogram differences and retained-row collisions. A collision
invalidates the histogram decoder's hypothesis.

[Li and Boyle](https://arxiv.org/abs/2311.13040) and
[Batle and Bednorz](https://arxiv.org/abs/2607.15326) motivate a planar
version. Use a finite set of allowed orientations and translations with
explicit normalization. Compare the full lost-pattern distributions
and complementary restrictions for two distinct legal patches. Matching
individual tile frequencies alone would overlook correlations.

## 5. Which observable algebra survives?

In the [two-detector example](proofs/physics-holography.md), losing
a nonconstant label kills some matrix units. Classify the recoverable
operators when several sectors share a visible label. The natural
comparison is [Almheiri, Dong and Harlow](https://arxiv.org/abs/1411.7041)
on bulk reconstruction, followed by the
[hyperinvariant networks](https://link.springer.com/article/10.1038/s41467-023-42743-z).
Require a specific boundary ordering and a family of encoders before
discussing intervals on that boundary. Test whether a proposed ordering
can be reconstructed from the disk probes themselves.

## 6. What would make the spin sign physical?

Compute the sign character on closed sheet cycles of a
[square-tiled return](suspension.md), keeping track of winding around
cone points. A spin structure requires frame data at those points.
An interference experiment would also require coherent controls and
a common endpoint. Comparing signs on unrelated open paths is
gauge dependent.

For the fermionic model choose a fixed ambient set of modes across
radii and specify a local interaction with a common notion of distance.
The disjoint-pair Hamiltonian of §6 has a constant gap. A proposed
transition could instead be tested through correlations and the
finite-size gap after coupling neighboring pairs. Keep the parity
constraint explicit as in [Szalay et al.](https://arxiv.org/abs/2006.03087).
Compare against cuts invariant under the generator, where the wire
entropy vanishes identically.

## 7. Can an arithmetic clock be derived?

The [scalar readings](proofs/physics-primes.md) leave many primes
unseen. Extend the readings to the smallest residue fields containing
a fifth root of order five for $p\ne5$. Compare their Frobenius orbits
with the invariant line in the permutation representation. Require a
reason internal to the dynamics for any weighting or projection.
Then derive a return time and check its prime powers and coefficients
against the [explicit formula](https://arxiv.org/pdf/1708.04122#page=17)
before comparing a single zero. A trace also needs a specified domain
and convergence argument. The [Fourier block bounds](proofs/physics-spectral.md)
apply at fixed return count and deteriorate near good rational
approximations. A claim about growing return counts needs new estimates.
