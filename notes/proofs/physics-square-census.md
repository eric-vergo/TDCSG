# Exact joint capacity on the signed square

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

A single unknown signed word acts on $k$ distinguishable six-level
registers in parallel. A joint decoder must return the requested action
label and preserve the message, including its coherences. No register
is lost and no ancillary system bypasses the action. One can read all
61440 projective labels and transmit **52 logical dimensions** in nine
slots. At ten slots the answer is **402**. Counting all strings in
the smallest ten-slot sector would allow 404.

The [Lean theorem](../../TDCSG/Physics/SquareCensusCapacity.lean)
covers every length and every erased phase subgroup allowed by
[the action model](physics-action-readout.md). The exact criterion is
the matrix-unit test `Readout` on all pairs of words, with arbitrary
complex encoding columns. The construction gives coherent joint readout on
the representative span, so the same decoder works entrywise with any
untouched finite reference. The general passage to a channel on the
whole input space is explained in the action guide. Probabilistic
identification, adaptive controls, and protection against an extra
independent fault are separate questions.

## The formula

Let $D$ be the diagonal subgroup and let $B\le D$ contain the common
scalars and be invariant under the planar action. The output identifies
the word modulo $B$. For a reference string $x$, let $K_x$ be the planar
stabilizer of its character restricted to $B$. Each extension $\chi$ to
$D$ differs from the character of $x$ by a character of $D/B$.
Count the ordered strings in the $\chi$ sector using at least three
distinct letters, writing $q_*(\chi)$ for this number. Include zero
when no such string exists. Then the largest logical dimension is

$$
 C_B(k)=\max_{x\in\{0,\ldots,5\}^k}
    \min_{\chi\text{ extending }\chi_x|_B}
    \left\lfloor\frac{q_*(\chi)}{|K_x|}\right\rfloor.
$$

This is `isGreatest_capacity`. [The equivalent feasibility test](../../TDCSG/Physics/SquareCensusSharp.lean)
is `achievable_iff_free`. It covers $k=0$ and the empty logical alphabet.
With no slots there is only the empty string, which is nonfree. Hence
every such label has capacity zero at length zero.

By sharp triple transitivity every string with three distinct letters
has trivial planar stabilizer. Fewer letters give at most $6^2<120$
images. Thus $q_*$ counts precisely the free strings. The lower bound
uses the [Hall selection and orthogonality argument](physics-action-readout.md#3-an-upper-and-lower-bound-for-each-restriction).
The main issue for the converse is to eliminate **all** short strings,
even when the encoder uses arbitrary superpositions.

## A signed converse for every erased subgroup

For positive dimension $b$, restrict the code without loss of dimension
to one character on $B$, chosen from an occupied coordinate $x$. Fix
any extension $\chi$ and write $P_\chi$ for its unnormalized diagonal
projector. Choose one word $u_p$ above each $p\in K_x$. The columns
$P_\chi V_{u_p}J_i$ are [linearly independent](../../TDCSG/Physics/ActionReadoutSector.lean)
over all $p$ and all logical indices $i$. This already gives the desired
bound if the sector is empty or contains no short string.

**Find a common phase reference.** For a string $y$ write $n_s(y)$ for
its number of occurrences of site $s$. Two strings have the same
diagonal character precisely when their residues modulo four differ by
a common shift. Indeed the opposite quarter turns at each pair of sites
detect all relative residues. Conversely all diagonal counters are even
in eighth-turn units and their sum is zero modulo eight. This proves
the equivalence even for different string lengths.

If two strings in the sector each use at most two sites, they jointly
omit some site. That site forces the common shift to be zero.
Reduce the counts of one short string modulo four and choose a reference
string $z$ with exactly those reduced counts. Its length may differ
from $k$ and may be zero. Its character is $\chi$, and every short
string in the sector contains every letter of $z$.
[This reference](../../TDCSG/Physics/SquareCensusMarker.lean) is an
auxiliary index in the proof and costs no queries. Let $H$ be the
subgroup fixing each letter in $z$. It fixes the full character
$\chi$, so $H\le K_x$.

**Group the columns.** For a lift $u$ with planar permutation $p$, put
$s(u)=p^{-1}\circ z$ and let $g_u$ denote its gain on a string. Set
$$
 a(u)=\frac{\operatorname{sgn}(p)}{g_u(s(u))},\qquad
 Y_{s,i}=\sum_{p\in K_x:\,s(u_p)=s}a(u_p)P_\chi V_{u_p}J_i .
$$
The coefficients are nonzero and the blocks are disjoint, so all these
sums are independent. Each block consists of the permutations $Hp$
for one $p\in K_x$, giving $|K_x|b/|H|$ sums.

**Check the lifted phases.** At an output coordinate $y$ in the sector,
two lifts of the same permutation differ by a diagonal applied at the
output. It multiplies the amplitude there and the denominator in $a$
by the same scalar, since $y$ and $z$ have the same diagonal character.
Appending any word $w$ above an element of $H$ permutes the summands
within their block. Its phase on the reference multiplies the denominator
by $g_w(z)$. Consequently
$$
 Y_{s,i}(\pi_w\circ y)=
 \operatorname{sgn}(\pi_w)\frac{g_w(y)}{g_w(z)}Y_{s,i}(y).
$$
The [transport proof](../../TDCSG/Physics/SquareCensusTransport.lean)
uses literal concatenation and reversal of signed words. It requires
no multiplicative choice of lifts.

Extend the letters of a short $y$ to a two-site set. Carry them to the
two inactive sites of the left square by a word $u$, turn the left
square once, and retrace $u$ with its inverse. The permutation is odd.
The central turn contributes zero ticks on both sites, and retracing
cancels each approach counter exactly. This word fixes $y$ and $z$
and has gain one on both, including the empty reference. Hence
[every signed sum](../../TDCSG/Physics/SquareCensusSigned.lean)
vanishes at every short coordinate.

**Count the remaining coordinates.** Each free $H$-orbit has size $|H|$.
One coordinate determines the whole orbit by the transport identity.
Thus $|K_x|b/|H|\le q_*(\chi)/|H|$, proving the formula. Lean avoids
dividing cardinalities. Independence gives an injection from the
block and message pairs to free orbits. Choose one free string per
assigned orbit and one permutation $p_0$ in each block. The label
$p$ in that block acts on the chosen string by $pp_0^{-1}\in H$.
Distinct $p$ give distinct strings by freeness. This produces the
required injection of all $|K_x|b$ indices.

## Computing the ranks

The [occupancy theorem](../../TDCSG/Physics/SquareCensusCounts.lean)
expands the same power of a sum of six monomials in two ways. The
ordered product counts strings and the multinomial expansion gives
$k!/\prod_s n_s!$ for each prescribed occupancy of total $k$.
Thus any statistic depending only on occupancies can be summed
over weak compositions. For the rank, process a list of named site
residues with $k$ slots left and at least $d$ further occupied sites
required. The [verified recurrence](../../TDCSG/Physics/SquareCensusRecurrence.lean)
is
$$
 P(k,d,a::L)=
 \sum_{0\le j\le k,\ j\equiv a\pmod4}
 \binom{k}{j}P(k-j,\max(0,d-\mathbf1_{j>0}),L).
$$
An empty list returns one exactly when $k=d=0$. Sum $P$ over all
four common shifts. A prescribed occupancy can contribute at only one
shift. The resulting `Census.rank` gives total rank at $d=0$ and free
rank at $d=3$.

[The character theorem](../../TDCSG/Physics/SquareCensusPhase.lean)
sets the first residue to zero. The other five residues give 1024
distinct characters, exhausting the dual of $D$. For the full
projective label $B=\{I,-I\}$, compatibility is exactly parity of
the sum, since the character ratio then descends to $D/B$. There
are 512 extensions and $|K_x|=120$. Permuting the five other names
preserves the counts. The resulting [arithmetic test](../../TDCSG/Physics/SquareCensusCapacity.lean)
`Census.projective_iff` only needs the 56 weakly increasing quintuples
before testing parity. Sorting need not preserve stabilizer orders for
a general $B$.

## Extremal sectors and query threshold

At eight slots, normalized profile $000222$ is absent. The trivial
profile has 1056 strings, all short. Every other compatible profile
has at least 1120 free strings. At nine, $000001$ and $033333$ have
6976 strings of which 6300 are free. These two shapes account for the
six choices of distinguished site. Every other compatible profile has
at least 8640 free strings. See the [kernel checks](../../TDCSG/Physics/SquareCensusProfiles.lean).
The [unconditional nine-slot theorem](../../TDCSG/Physics/SquareCensus.lean)
uses this lower count and the independent 315-coordinate upper bound
from the action guide. Five qubits fit, since their logical basis has
$2^5=32$ elements.

| Slots | A minimizing profile | Minimum free rank | Projective capacity |
|---:|:---:|---:|---:|
| 9 | 000001 | 6,300 | 52 |
| 10 | 000011 | 48,240 | 402 |
| 11 | 000111 | 344,256 | 2,868 |
| 12 | 000033 | 2,390,784 | 19,923 |
| 13 | 000003 | 15,375,360 | 128,128 |
| 14 | 000000 | 92,252,160 | 768,768 |
| 15 | 000001 | 707,266,560 | 5,893,888 |
| 16 | 000011 | 4,674,109,440 | 38,950,912 |
| 17 | 000111 | 29,437,624,320 | 245,313,536 |

The [series](../../TDCSG/Physics/SquareCensusSeries.lean) verifies
the lower tests and explicit minimizing profiles with kernel reduction.
The ten-slot witness has total rank 48512. Its 272 short strings
have counts $(1,9),(5,5),(9,1)$ on the distinguished pair.

No positive projective code exists through eight slots. A uniform
lower bound on the free ranks multiplies by at least six when one slot
is added. For each first letter, shift the tail frequency by the ratio
of the reference letter's phase to the chosen letter's phase.
This ratio is trivial on scalars. Prepending preserves freeness and the
six sets are disjoint. Thus $9+n$ slots always permit dimension
$\lfloor6300\cdot6^n/120\rfloor$. The threshold for exact parallel
identification is nine.

## Why the minimizing profile cannot repeat periodically

This last consequence is a written argument. The table suggests a
period of six, but even membership of the trivial profile among the
minimizers is not eventually periodic. Consider lengths divisible by
four. Write a diagonal as $d\in(\mathbb Z/4)^6$ with sum zero and put
$\lambda_d=\sum_j i^{d_j}$. Fourier inversion at the normalized
residue vector $r$ of even total gives the full rank
$$
 q_k(r)=\frac1{1024}\sum_d i^{-r\cdot d}\lambda_d^k .
$$
The central terms contribute $6^k/512$. The real and imaginary parts
of $\lambda_d$ are even and their absolute values sum to at most six.
The sum constraint excludes $\pm6i$ and $\pm4\pm2i$. Thus the only
remaining terms of modulus greater than four are the four choices
$\pm2\pm4i$. For $\lambda=2+4i$ the diagonals have four ones and
two zeros. Write
$$
 A(r)=\sum_{d:\lambda_d=\lambda} i^{-r\cdot d}.
$$
Conjugation and addition of two to every component give the other
three groups. Their combined contribution with the first is
$4\operatorname{Re}(A(r)\lambda^k)/1024$. All other terms together
have magnitude at most $4^k$. At most $15\cdot 2^k$ short strings
can be removed, by covering their supports with pairs.

At $r=0$ the coefficient is 15. Equality of its real part with 15
requires every four-site sum of $r$ to vanish modulo four. Comparing
two such sums makes all residues equal, hence zero after normalization.
Since the set of profiles is finite, directions of $\lambda^k$ in a
small arc about the negative real axis make the trivial profile the
unique minimizer for all sufficiently large such $k$. Its strict lead
has order $|\lambda|^k$, dominating both errors. In a small arc about
the positive real axis it cannot minimize.

Finally $\lambda/\bar\lambda=(-3+4i)/5$ cannot be a root of unity.
Its sum with its inverse is $-6/5$, a rational noninteger, whereas a
rational algebraic integer must be integral. Hence the argument of
$\lambda$ is an irrational multiple of $\pi$. Its powers on the
multiples of any fixed $4p$ visit both arcs infinitely often by
irrational rotation density. This contradicts any eventual period $p$.
A next question is to identify the minimizing profiles on all arcs,
including the competition from the modulus-four terms at the boundaries.

## Replay

    lake build TDCSG.Physics.SquareCensus
    lake env lean scripts/physics/SquareCensus.lean
    lake env lean --run scripts/physics/ActionReadout.lean
    lake env lean --run scripts/smoothing/CollectiveRanks.lean

The [downstream checks](../../scripts/physics/SquareCensus.lean) exercise the
zero-slot case, both sides of the nine-slot cutoff, the ten-slot
obstruction and the exceptional rank values. They also print axiom
dependencies. The last two commands are independent finite experiments.
