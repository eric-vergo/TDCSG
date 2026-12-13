# A binary code for one known erasure and collective relabeling

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For even $N\ge4$, use one logical basis vector for each nonconstant
even-weight $N$-bit word up to complementation. Encode the basis vector
associated to $w$ as $(|w\rangle+|\bar w\rangle)/\sqrt2$. The dimension is
$2^{N-2}-1$. For $N=4$, representatives are `0011`, `0101`, and `0110`.
[Explicit qutrit](../../TDCSG/Walls/ErasureCodeQutrit.lean)

The channel erases one known register. On the remaining ordered registers it
can apply any common permutation of the physical site alphabet, with a
different permutation allowed for each erased bit. The code satisfies the
conditional Knill–Laflamme equations for these errors. A single recovery
map for each erasure position recovers all logical outer products, so it
also preserves their complex linear combinations. The error permutes basis
states without introducing site-dependent phases. The
[dimension bound](walls-erasure-bound.md) applies to arbitrary complex
encoding columns on the binary strings.

## Parity and the syndrome

Choose the representative whose first bit is zero. The last $N-2$ bits
are free and the second bit supplies even parity. The all-zero free tail
would give the constant complement pair, so excluding it leaves exactly
$2^{N-2}-1$ words. The nonconstant even words of even length have at least
two copies of each bit. Both labels therefore survive any one erasure.
[Binary word and cardinality proofs](../../TDCSG/Walls/ErasureCodeWords.lean)

For each erased bit $b$, exactly one of the two words contributes. Read
zero as the image of $b$ and one as the image of the other bit in this
branch. The normalized survivor string has even weight, because its
omitted normalized bit was zero. The survivor length is odd, so swapping
the two labels would change this weight parity. The survivor tuple thus
determines the ordered syndrome, then the normalized bits. Insert zero
at the erased position and choose the representative with first bit zero
to recover the logical label. [Amplitude and syndrome proofs](../../TDCSG/Walls/ErasureCodeSyndrome.lean)

The overlap of two conditional amplitudes is one half when both their
logical labels and ordered syndromes agree and zero otherwise. The
syndrome for a branch is independent of the logical label. The recovery
identifies the logical label and syndrome on the surviving basis tuples
and takes the partial trace over the syndrome. Each erased-bit branch
contributes one half of the original logical outer product. Their sum is
the original. The Lean identities concern the span of the admitted tuples.
The [referee report](referee-report-walls-erasure.md#model-and-recovery)
explains how to extend recovery to arbitrary inputs.
[Recovery proof](../../TDCSG/Walls/ErasureCodeRecovery.lean)

## The constant pair when the two sites form a block

If any two disk-permutation images of the site pair are equal or disjoint,
a single surviving symbol determines the unordered image of the pair.
The parity argument then orders its labels even when the survivor tuple
is constant. Including the constant complement pair increases the dimension
to $2^{N-2}$ under this block condition. [Block variant](../../TDCSG/Walls/ErasureCodeSyndrome.lean)

## Related error models

The four complementary pairs including the constant pair give the
four-qubit basis of Grassl, Beth and Pellizzari, up to ordering and
normalization. [Four-qubit erasure code, p. 3](https://arxiv.org/pdf/quant-ph/9610042#page=3)

[Migdał and Banaszek](https://arxiv.org/abs/1107.3786) treat loss of one
particle together with collective $\mathrm{SU}(d)$ decoherence. Here the collective error is a
permutation of site labels that may move them outside the original two-site
alphabet. The surviving register positions retain their order.

## Prospective combination with the plane encoding

Above the critical radius, use the one-site Borel chart $H$ to assign the
two sites $H(p,u-2)$ and $H(p,u+2)$ to a plane point with Penrose address
$p$ and residual $u$. The residual bound $|u|\le\varphi-1<1$ separates
the two shifted residual sets. The chart places distinct residuals in
disjoint disk orbits, so a single observed survivor under an unknown
collective disk word determines its original bit and $u$. A Borel decoder
can take the first inverse word in a countable enumeration that puts the
survivor in the chart image and read the second chart coordinate. For an
authorized Penrose move, one edge word moves both sites to the new vertex
at the same residual. [One-site plane chart](../../TDCSG/Walls/PlaneFoldChart.lean)

The residual is classical information. At each fixed residual the four-site
code protects a coherent qutrit. Across distinct residuals, the erased site
can distinguish the residual sectors because their possible basis labels
are disjoint. Tracing out that site removes the off-diagonal terms between
the sectors.

A geometric variant uses the ordered pair with mean $C(p)$ and
half-difference $\sigma(1+u)/2$. This half-difference is nonzero and its
real part is positive for every allowed $u$. With both sites available
in their original coordinates, the sign of the real part of their
difference fixes the ordering and the difference recovers $u$.
[Two-site plane encoding](../../TDCSG/Walls/PlanePair.lean)
