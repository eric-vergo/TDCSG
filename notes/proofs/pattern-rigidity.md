# Equality on even interval tables

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**At $m=2k$ sites, $k\ge2$, every optimal encoder uses precisely one
parity of complementary pairs. It recovers a known loss $S$ exactly
when $|S|\le1$.** This holds for arbitrary complex amplitudes on the
[common table](pattern-synthesis.md). Optimal means $k$ orthonormal
logical columns correcting every singleton, the [capacity](pattern-capacity.md).
Fix the columns before choosing the loss. Preparation is directly on
$m$ qubits of total dimension $2^m$, with no register for a row,
phase or starting point. The decoder knows $S$.

## All the encoders

Write $P_t=1^t0^{m-t}$ and $Q_t=\overline{P_t}$, $0\le t<m$.
Choose $p\in\{0,1\}$ and $k$ arbitrary phases $|z_i|=1$. Form
$$
 C_i=\frac{|P_{2i+p}\rangle+z_i|Q_{2i+p}\rangle}{\sqrt2},
 \qquad 0\le i<k.
$$
The answer is exactly $V=CU$ for a unitary $k\times k$ matrix $U$.
Each $C_i$ uses a balanced binary choice. Forming a general column also
requires the indicated coherent logical combination.
[Lean, `normal_form`](../../TDCSG/Tiling/PatternRigidity.lean)

For necessity, select a basis among the amplitude rows on $P_t$.
The [singleton tests](../../TDCSG/Tiling/PatternCapacityUpper.lean)
give spanning, proportionality to the opposite row by a phase,
and collinearity on adjacent occupied classes. Each selected class
and its successor therefore form a disjoint two-site arc. Equality
covers the cycle, forcing alternation. An occupied gap would make
the two neighboring basis rows dependent, including across the seam.
Thus the selected rows and their opposites are the entire support.
Multiply each selected row by $\sqrt2$ to obtain $U$.
Since the $C_i$ are orthonormal, $V^*V=U^*U=I$.
[Parity proof](../../TDCSG/Tiling/PatternRigidityParity.lean) ·
[Factorization](../../TDCSG/Tiling/PatternRigidityBasis.lean)

## The information in the erased sites

Pair site $2i+p$ with the following site modulo $m$. For $p=1$ the
last pair is $\{m-1,0\}$. Flip the bit at zero in that case to read
the pair as equal bits. After this fixed convention, $P_{2i+p}$
has ones on the first $i$ pairs and zeros elsewhere. In the $C$ basis
the [two tests](../../TDCSG/Tiling/PatternRigidityLoss.lean) for
nonempty $S$ are exact.

| What the erased register reveals | Necessary and sufficient condition |
|---|---|
| A computational outcome probability differs between two letters | $S$ meets at least two pairs |
| Some off-diagonal logical matrix unit has nonzero erased image | $S$ contains a whole pair |

For the first test a cut between two touched pairs distinguishes their
bit relation from that for letter zero. Within a pair each letter gives
the same two complementary outcomes with probability $1/2$ each.
For the second test let $w_{ia}$ denote the word of letter $i$ with
mask $a$ and put $c_{i0}=1/\sqrt2$, $c_{i1}=z_i/\sqrt2$. The
compression at erased strings $w_{ia}|_S,w_{jb}|_S$ has entry
$$
 G_{ij}=\overline{c_{ia}}c_{jb}
   \;\mathbf1\{w_{ia}|_{S^c}=w_{jb}|_{S^c}\}.
$$
Other strings for these letters give zero. A nonempty loss fixes the
mask in each letter, so no two terms cancel. A missing pair makes
successive letters collide, reversing the mask on wraparound. A
survivor from every pair determines the entire word. These prove
`populations_iff`, `gram_entry` and `coherence_iff`. All compressions
are scalar exactly for $|S|\le1$, giving both the converse and
`recoverable_iff` by [exact recovery](../../TDCSG/Tiling/DistanceRecovery.lean).

The two kinds of leakage can coexist. At $m=6,p=0$, lose $0,1,2$.
The distinction also depends on the logical basis. Each matrix
becomes $U^*GU$, preserving scalarity. At $m=4,p=0,z_i=1$, losing
$0,1$ gives, at erased strings $00,11$,
$$
 G=\tfrac12\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad
 U=\tfrac15\begin{pmatrix}3&4\\-4&3\end{pmatrix},\quad
 U^*GU=\tfrac1{50}\begin{pmatrix}-24&-7\\-7&24\end{pmatrix}.
$$
The rotated basis states differ in an erased off-diagonal entry even
though the computational histograms coincide. The matrix in the
original basis tests a real coherence. Nonzero leakage alone does
not imply access to both quadratures of an unknown phase.
[Downstream tests, `both`, `original`, `rotated`](../../scripts/tiling/PatternRigidity.lean)

## Provenance and limits

[Installed rigidity](../../TDCSG/Tiling/PatternRigidity.lean) identifies
the full dictionary on the prescribed closed seed packets, the fivefold
progression with arbitrarily late witnesses in one path, and the periodic
control of slope $m/(2m+1)$. In table order on the integer line the
diameter is $m-1$, and every pair fails, adjacent or scattered. Return
time distances scale by the chosen stride. The internal chart sites
need not preserve that metric. This result supplies no spatial tiling
legality or gate count. Compare the spatial erasures in
[Li and Boyle, §III A](https://arxiv.org/pdf/2311.13040#page=3),
the complementary construction of
[Smolin, Smith and Wehner, Lemma 1](https://arxiv.org/pdf/quant-ph/0701065#page=2)
and the matrix test of
[Knill and Laflamme, Theorem 3.2](https://arxiv.org/pdf/quant-ph/9604034#page=13).

**Odd length leaves real freedom.** At $m=5$ the optimal columns
$(P_0+Q_0+P_1-Q_1)/2$ and $(P_3+Q_3)/\sqrt2$, writing words for
kets, occupy three classes. At site zero the two transition terms
are $1/4$ and $-1/4$ and cancel.
[Lean, `odd_slack`](../../scripts/tiling/PatternRigidity.lean).
For $2k+1$ with $k\ge2$, each occupied run contributes at most
one direction. Thus there must be at least $k$ runs separated by at
least $k$ gaps. This counting argument leaves $k$ isolated classes
or one adjacent doublet and $k-1$ isolated classes. The next test
is to formalize the odd normal form and determine which two-site
losses survive the interference within that doublet.
