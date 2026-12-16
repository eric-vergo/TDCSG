# One orbit with the full table of plane cuts

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For each $m>0$, every orbit in the union of the two closed disks at
the fivefold necklace radius contains $4m$ distinct sites that realize
the common $2m$-row table by affine half-planes. A row chooses one
of two prescribed partitions of the four sites in each copy. The two sides of each local partition can trade
places. One half-plane acts on all copies. The set of realized words
within this menu is exactly the common table. Each row has a strict
witness and the same witnesses work throughout one open neighborhood
of the placement. [Lean theorem](../../TDCSG/Tensor/CutSynthesisGeometry.lean)

Number rows and copies from zero and write
$$
B(i,j)=1 \quad\Longleftrightarrow\quad j<i\le j+m .
$$
The four experiments give the same labelled rows. On the golden return
path a row is read at selected terms of an arithmetic progression.
A periodic mechanical word gives a symbolic control at each size.
In a registered crop, occupancy at a fixed set of sites reads a
seed packet. In the plane experiment the sites stay fixed and the line
moves. The [downstream proof](../../scripts/CutSynthesis.lean) identifies
the plane words with the golden rows sampled after any given prefix.
The stride depends on $m$, and the starting times can depend on the
prefix. The plane sites belong to one chosen necklace orbit. That
placement and the return record are separate realizations.
[Three earlier realizations](pattern-synthesis.md)

## The affine construction

The labels of the four sites are $(a,c)$ with $a,c$ binary.
For partition bit $v_j$ and reversal flag $b_j$, the designated
side includes the site with $c=(a\land v_j)\mathbin{\mathrm{xor}} b_j$
in each pair $a$. Thus a plane cut in the menu must separate the
two sites of each pair. The partition bit says whether the two
projected differences have opposite signs. The oriented set of sites
above the line determines both bits $v_j,b_j$.

Rank the directions of the two pairs in copy $j$ at positions $j$
and $j+m$ of a single list. In the template, the pair of index $k$
is at the two points $\pm s(k+1)(k,1)$, using the plus sign at label
$c=0$. The scale $s=1/[2(2m+1)^2]$ puts the points inside the unit
ball. Their signed heights distinguish all sites. A line through the
origin with functional $t y-x$, at $t=i-\tfrac12$, makes the
difference positive at precisely the indices $k<i$. There is no
point on the line. The signs at $j,j+m$ disagree precisely at the
columns with $B(i,j)=1$. The flag is $b_j=1$ precisely when $i\le j$.
[Definitions and witnesses](../../TDCSG/Tensor/CutSynthesisGeometry.lean)

For the converse, let $d_k$ be the directed difference from
$c=1$ to $c=0$ at index $k$. The upward components of $d_k$
are positive and $\det(d_i,d_j)<0$ for $i<j$. These strict
inequalities suffice under perturbation. An affine separator in the
menu projects every $d_k$ to a nonzero number, even when an excluded
site lies on its boundary. Choose a common sign of the normal so
its first component is nonpositive. The planar determinant identity
with reference vector $(1,0)$ rules out a negative projection
followed by a positive one. In fact, the two coefficients
$\det(d_k,(1,0))$ are negative, and the term involving the first
component of the normal is nonnegative. A negative projection
followed by a positive one would give opposite signs on the two
sides of the identity. The positive projections therefore form a
prefix. Reversing the normal reverses every sign and leaves pairwise
disagreement unchanged. The all-positive endpoint gives the same
partition word as the all-negative endpoint, namely row zero.
[Determinant identity and converse](../../TDCSG/Tensor/CutSynthesisGeometry.lean)

Injectivity, the ordered determinants and the fixed strict witnesses
are finitely many open conditions. The density theorem at the
necklace radius lets us choose one orbit site for each label inside
a product neighborhood of the template. It supplies an existence
proof with independently chosen sites. Quantitative installation bounds
and a numerical margin for the chosen orbit placement remain open.
In the theory of linear separability,
the signs on the differences are homogeneous threshold tests.
Here they must come from an affine threshold on the actual sites.
Every table row has that stronger witness. [Orbit placement lemma](../../TDCSG/Tensor/SeparatedMasks.lean)
[Density theorem](../../TDCSG/Supercritical/FiveEndpoint.lean)
[Hearn et al.](https://arxiv.org/abs/2302.12950)
[Cover, Theorem 1](https://isl.stanford.edu/~cover/papers/paper2.pdf#page=1)

At three copies the realized words are `000 100 110 111 011 001`.
Allowing an arbitrary offset and local reversals still excludes
`101` and `010`. At one copy both words occur. A high-threshold
cut produces the empty set, outside the menu at every positive
size. At zero copies the empty word is realized and the table has
no rows. [Cardinality and controls](../../TDCSG/Tensor/CutSynthesis.lean)
[Public-import checks](../../scripts/CutSynthesis.lean)

## Ranks and logical dimension

Swapping the sides of a local partition transposes its flattening.
Rank multiplicativity therefore gives the target rank $4^m$ and
summand rank $4^{d_H(w,B_i)}$ on every admissible physical cut,
where $w$ is the summand word and $d_H$ counts differing bits.
The labelled profile on ordinary prefixes determines $w$ by the
successive rank ratios. For the full menu one summand can guarantee
rank $4^{\lfloor(m-1)/2\rfloor}$, attained by an alternating word.
The sharp raw fraction is $4^{-(\lfloor m/2\rfloor+1)}$. After
multiplication by the number $2^m$ of terms it is $1/4$ for even
$m$ and $1/2$ for odd $m$. The preceding oriented-prefix
placement uses $m+1$ cuts and has sharp raw fraction
$4^{-\lceil m/2\rceil}$. [Rank transfer and sharp bounds](cut-synthesis-rank.md) ·
[Oriented-prefix result](separated-masks.md)

What if the observer forgets which line gave which rank? Choose one
physical cut for each of the $2m$ rows and keep all multiplicities.
Complementing every bit of $w$ leaves the multiset of ranks unchanged.
Indeed, exchanging the two halves of the table complements every row,
so the mismatch counts agree after this permutation. The
[independent proof](../../scripts/CutReview.lean) applies to every such
choice of representatives. It uses no probability distribution on
lines. Further ambiguities, noise tolerance and optimization over
unrestricted partitions remain open here.

Use the same words as the support of amplitudes on $m$ qubits.
For $m\ge2$, the largest logical dimension correcting every known
singleton loss is $\lfloor m/2\rfloor$. The downstream transfer
rewrites the support condition directly in terms of plane
realizability. It uses the same linear algebra as on the ordered
table. The encoder supplies the amplitudes. The lost register is
one of the $m$ bits of the word, while the geometry places four
sites per bit. In the five-site example, the two logical basis
inputs give identical states on the erased block $\{0,1\}$. That
block still distinguishes the two equal superpositions with opposite
signs. Even pairs of the same separation can differ in recoverability. A test on a
new table is to compare the pairs of rows that become equal after
deleting one column. Those pairs govern the compressed
off-diagonal entries. [Capacity and erasure controls](pattern-capacity.md)
[Support transfer](../../scripts/CutSynthesis.lean) ·
[Five-site plate and phase test](capacity-plate.md)

### Certifying the support by ranks

The rank formula also works in reverse. Given **any placement** and
a word $v$, ask whether the summand indexed by $v$ has rank one on
some admissible physical cut. This happens exactly when $v$ occurs
as a partition word. Indeed, rank one means zero mismatches, regardless
of the local reversals. This gives a test for each occupied basis string
of an encoder, with the witnessing line allowed to depend on the string.
For the full table on seven copies the [independent test](../../scripts/CutReview.lean)
recovers the capacity bound of three logical states using this test.
There is no assertion that ranks supply the amplitudes of the encoder.

A separate question is whether another arrangement of the $4m$ sites
could make the best simultaneous fraction smaller. As a normal turns
through a half turn, each nonzero directed difference changes sign once.
The partition bit records whether two such signs differ. This suggests
balancing the intervening intervals by
[the two-color method](https://doi.org/10.4230/LIPIcs.STACS.2011.531).
To transfer a guarantee one must also handle tied directions, null
differences and cuts through sites.

## What the nine turns measure

**Arithmetic dimension.** For polynomials with zero constant term,
the Mahler measurements detect positive chain totals under the
stride hypotheses by counting the distinct conjugates of sampled
phases over the coefficient field. At base 512 the first
missed degrees for the progression $1+9j$ are $2,4,8,64$ over
$\mathbb C,\mathbb R,\mathbb Q(\zeta_3),\mathbb Q$, respectively.
At degree seven four samples on that progression suffice over
$\mathbb Q(\zeta_3)$. Over this field $4+9j$ adds no conjugates to the
row at $1+9j$. This is an exact redundancy test for the removal of
whole progressions. It leaves minimal finite sampling and noise
stability open. The directed tower imposes field membership on the
ratio of physical displacements. Fix an irrational slope in $(0,1)$
in the rotation field. For admissible pairs of cyclotomic degree
four, the infimum of tower radii is the first radius. The golden
slope qualifies at $(5,10)$ and is unavailable at order seven.
At seven every qualifying slope works above $1.623576155884372$. The finite
directed certificate would prove algebraicity if found at onset.
In the directed example, an active periodic walk in the disks
violates the chosen routing graph. An infinite trajectory follows
that graph from the very same coordinate. The existence of such a
certificate at the sevenfold onset is open. For a test of this distinction,
seek overlapping directed cells where no common bounded return
level accounts for the legal itinerary. [Relative Mahler criterion](mahler-field.md)
[Directed legality and arithmetic](directed-trap.md)

**Resource costs.** The registered table needs an internal crop
of radius proportional to $m$ at fixed $r$ at or above the
necklace radius. The physical seed packet radii have order $1/m$
and the reader needs $\lceil\log_2(2m)\rceil$ adaptive bits on
the installed list. The surviving ball is disclosed before its
sites are chosen. The crop lower bound applies at $m\ge6$. The best constants and
the cost of alternative tables are open.
An explicit cost bound for installing the plane table would need
control of orbit words as well as the size of the perturbations.
At order five and radius $5/2$, count signed letters including idle
turns. Take arrivals within $L$ letters of the midpoint. A pair-specific test of depth at
most $D=28L^2+5L$ separates any two such arrivals. One word
returning every candidate in a list of size $q$ costs at most
$2q^2D$. The class-refinement test asks whether $q-1$ such
probes with retracing suffice, by increasing the number of
distinct records at each step. Penrose incidence selection from
the recovered arrivals remains open. [Crop, packet and read costs](linear-crop.md)
[Arrival depth and returning tests](swap-transcript.md)

**Stability and symbolic reconstruction.** For three taps of the
same positive magnitude $u$ at distinct sites, the cancellation
estimate $u|c(x)|^2\le16\varepsilon M$ holds with mass budget $M$
and uniform residual $\varepsilon$. At unit mass budget, two is the
least natural exponent that works uniformly. Three coincident taps can
annihilate all readings. Varying unequal strict triangles already
defeat a uniform quadratic bound. The next
test uses a fixed unequal magnitude triple and an exact translation
identity before treating near-degenerate triples. For the golden
contiguous-factor qubit, a different inverse-square estimate
concerns the logical signal leaked to a single erased register.
For the stated construction at $q\ge1$ and $n\ge24q-12$ the maximum
one-site gap is $1/q^2$, and the known singleton is exactly
recoverable at zero-based sites $k\ge2q$. The probabilities on
the first $2q$ sites enter the proposed coherent decoder and
matching Bell infidelity estimate. That estimate is open. A small
bias alone cannot certify exact recovery. The mask estimate
concerns a scalar signal under translations, while the code
estimate concerns the complementary output of one encoder.
[Mask variance and obstructions](mask-variance.md)
[Golden leakage and exact singleton test](golden-leak.md)

On the two-sided logistic layer with positive turns, equal order
$n>0$ and common width $0<h\le1/100$, a word of $4n$ letters has
entropy $\log 9$ per word. The number of sites fixed by its
$q$-th iterate is $9^q+1$ for $q>0$. The ternary marks have
two sign lifts, one on each side of the axis. A repeated block
with odd switch parity interchanges the physical lifts, so its
mark period can be half its physical return period. The script
exhibits that doubling. This supplies a reconstruction control
for oriented cuts as well. The sites above a line identify the
local flags. For a fixed partition word, the ranks coincide across
reversal flags, even when the selected sites differ. The finite
mark test suggests checking whether
a comparable orientation reading remains when the two disk
widths or rotation signs are chosen separately. [Physical periods and sign lift](rim-trace.md)
[Local rank invariance](cut-synthesis-rank.md)

## Reproduction

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.Tensor.CutSynthesis
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true scripts/CutSynthesis.lean
```

The script checks the three-copy orbit installation, the missing
alternating words, the one-copy boundary, the late return rows and
the support-capacity equivalence. It prints the dependencies on
`propext`, `Classical.choice` and `Quot.sound`.
