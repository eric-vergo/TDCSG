# Sharp binary dimension after one known erasure

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix two distinct physical sites $A,B$. Every register has the same binary
alphabet. One register is lost and its position is known. On all surviving
registers the same unknown disk permutation acts, with their order preserved.
It may depend on the lost bit. The action introduces no site phases.
The encoding can have arbitrary complex amplitudes on binary strings.
The dimension $K$ counts orthogonal logical states.

For every **even** number $N\ge4$ of registers, the maximum dimension is

* $2^{N-2}$ if any two translates of the alphabet are equal or disjoint,
* $2^{N-2}-1$ otherwise.

The first condition says the alphabet is a block for the group action.
When the sites can be chosen anywhere in the closed disk union and
$r\ge0$, write $S$ for the fivefold necklace radius. The exact maxima are

| Registers | $0\le r<S$ | $S\le r$ |
|---|---:|---:|
| Four | 4 | 3 |
| Six | 16 | 15 |
| Even $N\ge4$ | $2^{N-2}$ | $2^{N-2}-1$ |

All smaller dimensions occur by retaining fewer logical columns.
[ErasureBoundSharp](../../TDCSG/Walls/ErasureBoundSharp.lean) proves both
classifications. Its dimension sets take $N-2$ as their first parameter.
The upper bounds below also hold for odd $N\ge3$. Sharpness for odd
register counts remains open here.

## Conditional overlaps

[ErasureCodeBasic](../../TDCSG/Walls/ErasureCodeBasic.lean) requires
orthonormal encoding columns $V_k$. At a known erasure position $i$, let
$u_{b,k}(x)$ be the amplitude of $V_k$ on the string obtained by inserting
bit $b$ into the survivor string $x$ at $i$. For each pair $b,d$ of lost
bits and each pair $g,h$ of collective errors, the Knill–Laflamme equations
require the matrix

$$
\left[\sum_{x,y}\overline{u_{b,k}(x)}u_{d,l}(y)
          \mathbf 1_{\{g(x)=h(y)\}}\right]_{k,l}
$$

to be scalar. Here $g(x)$ applies $g$ to the physical site at each position
of $x$. The erased bit is unknown, so cross terms $b\ne d$ are required.
These equations are separate for each known erased position.

## Why some position requires two survivor dimensions per logical state

Take both errors to be the identity. At each position the two branch
vectors have the same Gram matrix for every logical column. Branches
from different logical columns are orthogonal.

Suppose the $2K$ branch vectors at a position are linearly dependent.
Choose a nonzero coefficient pair from a dependence, at logical column
$k$. Taking inner products with the two branches at $k$ shows that this
pair annihilates the branch Gram matrix. Since the matrix is common,
the same pair forms a zero linear combination at every logical column.
Consequently one bit value determines the other by multiplication by
a fixed scalar, independently of the other bits and of the logical column.

If this happened at every position, change bits one at a time to the
determining values. Every row of the encoding matrix would be a multiple
of the same row, impossible for two orthonormal columns. Thus for $K\ge2$
some position has $2K$ independent vectors. The survivor space has dimension
$2^{N-1}$, giving $K\le2^{N-2}$. The case $K\le1$ is immediate.
[Rank proof](../../TDCSG/Walls/ErasureBoundRank.lean)

## A single shared output site

Failure of the block condition means some two translates intersect in
exactly one site. Let $p,q$ be the unique matching bits. They need not be
equal. Only the constant strings $p^{N-1},q^{N-1}$ can collide. The
conditional overlap becomes

$$
\left[\overline{u_{b,k}(p^{N-1})}\,u_{d,l}(q^{N-1})\right]_{k,l}.
$$

This outer product has rank at most one. A scalar matrix of size $K\ge2$
with that rank is zero. If any first factor is nonzero, every second
factor is zero, since every pair of lost bits is tested. Thus at each
erasure position one constant tuple is absent from all branches.
The independent vectors fit in at most $2^{N-1}-1$ coordinates.
Integrality gives $K\le 2^{N-2}-1$.
[Collision proof](../../TDCSG/Walls/ErasureBoundCollision.lean)

The [complement construction](walls-erasure-code.md) attains both bounds.
For even $N$ it uses equal superpositions of even strings and their bitwise
complements. The full family works on block pairs. Omitting the pair of
constant strings works even against arbitrary collective permutations of
the physical sites.

## Where the disk geometry enters

Below $S$ at positive radius, two sites in the open left disk from the
[common syndrome segment](../../TDCSG/Walls/FoldSyndrome.lean) have
equal or disjoint translates. At radius zero the two centres are fixed.
At and above $S$, any block pair would have equal stabilizers, since a
permutation fixing either site must preserve the pair and fix the other.
[ErasureBound](../../TDCSG/Walls/ErasureBound.lean) rules this out.

In fact the [stabilizer proof](../../TDCSG/Walls/FoldStabilizer.lean)
gives more. If every word fixing $q$ fixes $p$, any letter moving $p$
must move $q$. Conjugation propagates this implication along a word.
A letter active at $p$ preserves their distance, even when $p$ is its
centre, since either action on $q$ preserves distance to that centre.
Density near a punctured centre then bounds the distance by $r$.
A word valid at $p$ is now valid at $q$ as well. Dense translations and
compactness force $p=q$. For distinct sites we can therefore prescribe
which one is fixed and which moves.

Comparing the identity with these directed permutations rules out **both**
constant survivor strings when $K\ge2$. Every nonzero amplitude must lie
on a string of weight between $2$ and $N-2$, since erasing an isolated bit
would leave a constant string. In particular four registers force weight
two. [Support proof](../../TDCSG/Walls/ErasureBoundWeight.lean)

## Further questions

These directions are proposals beyond the proved classification.

1. **Five registers.** For arbitrary collective permutations, a four-column
   candidate uses the four weight-two words through one fixed vertex and
   their complements. To seek a matching upper bound, split the logical
   amplitudes into matrices $V,W$ indexed by edges of the complete graph
   on five vertices, using weights two and three respectively. Summing
   single-position occupations should make $V^*V,W^*W$ scalar. By symmetry
   take $V$ of full column rank. The swap on survivors should force
   $V^*M_iV$ scalar, where $M_i$ exchanges complementary edges among the
   four vertices other than $i$ and vanishes on the star of $i$.
   Its positive, negative and zero indices are $3,3,4$. For $K\ge5$ the
   scalar must vanish. Then $U=\operatorname{range} V$ restricts to at
   most three dimensions on those six edges, so it meets each star in at
   least two dimensions. For distinct $i,j$, project the two star pieces
   away from edge $ij$. On the remaining three vertices isotropy should
   give $\bar x_a y_b+\bar x_b y_a=0$ for all distinct $a,b$. A nonzero
   $y$ leaves at most one dimension of choices for $x$. Thus deleting
   $ij$ must lose rank, forcing its basis vector into $U$. Doing this
   for every edge contradicts isotropy. This proposed argument still
   needs verification. Disk alphabets without a swap require separate work.
2. **Finite word budgets.** For a fixed finite family of errors,
   [finite error codes](../../TDCSG/Walls/FiniteErrors.lean) suggest
   choosing the pair to attain the larger dimension even at high radius.
   Each fixed pair at $r\ge S$ eventually has a finite witness to its loss.
   Can uniform finite stabilizer tests force the diameter of every pair
   attaining the larger dimension to tend to zero as the budget increases?
