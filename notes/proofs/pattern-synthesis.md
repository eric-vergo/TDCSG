# One maximal table from three experiments

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

One fivefold trajectory supplies a maximal binary table at every width.
The same entries identify a registered seed using the least possible
number of installed sites and the least possible number of adaptive
reads. A periodic word can explain the entire table at any one size.
For two or more columns we determine its least possible period among
mechanical words.

## Ordered equality

For $m>0$ take $2m$ rows and $m$ columns, numbered from zero. Put
$$
B(i,j)=1 \quad\Longleftrightarrow\quad j<i\le j+m.
$$
For example, the rows at $m=3$ are
`000 100 110 111 011 001`. The last bit identifies the half of the
table. Within either half each column tests a threshold.

**Theorem.** For each $m$ the following experiments give $B$ entry by
entry. See [`common_table`](../../TDCSG/Tiling/PatternSynthesis.lean)
and the [downstream statements](../../scripts/tiling/PatternSynthesis.lean).

1. Take the fivefold return path from phase zero at the first radius.
   Read whether a return has length six. There is a stride $k>0$ such
   that, after any prescribed prefix, one can take starts $s_i$ and
   read $B(i,j)$ at returns $s_i+jk$. All taps fit in one legal finite
   path (`one_path`). The stride may depend on $m$.
2. At any $r$ at least the fivefold necklace radius, fix the $2m$
   closed [seed packets](adaptive-rows.md) with centers $-i/(2m+1)$
   and radius $1/[32(r+1)(2m+1)^2]$. Disclose a common erased set
   with arbitrarily large holes. Then choose $m$ distinct surviving
   sites $u_j$ from weight-zero labels. Membership of $u_j$ in chart
   zero is exactly $B(i,j)$ throughout packet $i$.
3. Let $q=2m+1$. Take the zero-intercept mechanical word of slope
   $m/q$, stride two and starts $2q+1-2i$. It has period $q$.
   This is a symbolic control. No disk realization at that slope is
   assumed.

Both temporal experiments exhaust their respective languages. Allowing
every real intercept on the indicated taps adds no rows. The geometric
claim concerns the specified packets, with no such assertion about all
seeds in the disk union. The correspondence of entries gives neither
a conjugacy of the motions nor a method for preparing amplitudes.

## Counting, attaining and testing the period

The mechanical bit at $t$ is the increase of $\lfloor x+ta\rfloor$
on advancing one step, for $0\le a\le1$. A list of $m$ taps has at most
$2m$ phase cuts. Translate the intercept by the first tap times $a$
before reducing modulo one. Zero is then one of the cuts. The largest
cut at or below a phase gives the same row, including at ties. Thus
even repeated or unordered taps yield at most $2m$ rows.
[`card_language_le` and `Reads.exhaust`](../../TDCSG/Tiling/PatternSynthesisBasic.lean)

For irrational $0<a<1$, use density to choose $ka$ congruent to
$-b$ modulo one with $b>0$ and $mb<\min(a,1-a)$. At tap $j$ the
phase decreases by $jb$. For row $i$ take a starting phase in
$[x_i,x_i+b)$, where
$$
x_i=\begin{cases}
1-a+(i-1)b & i\le m,\\
1+(i-m-1)b & i>m.
\end{cases}
$$
Use these representatives before reducing modulo one. The shifted
phases stay in $[0,2-a)$, so only $[1-a,1)$ reads one. Substitution
gives $B$. Every tail hits the interiors of all these intervals.
The golden slope $a=(\sqrt5-1)/2$ gives the fivefold record. For the
rational control take $b=1/q$. The starts hit the left endpoints
$x_i=(m+i)/q$ modulo one.
[`irrational_table`, `fivefold` and `periodic_table`](../../TDCSG/Tiling/PatternSynthesisStride.lean)

The rows are distinct. Hence a fixed source with positive period $p$
requires $2m\le p$, regardless of the stride or starts. Equality uses
every residue once in the last column, giving $m$ ones per period.
In a mechanical word adjacent bits sum to at most one if $2a\le1$
and at least one if $2a\ge1$. The mean of these pair sums would be
one, forcing alternation. For $m\ge2$ this contradicts the row count.
Thus **$2m+1$ is the minimum** even allowing arbitrary intercept,
slope in $[0,1]$, stride and starts.
[`Reads.mechanical_period`](../../TDCSG/Tiling/PatternSynthesisPeriod.lean)
and [`least_period`](../../scripts/tiling/PatternSynthesis.lean)

The [independent tests](../../scripts/reviews/PatternReview.lean) attain
$2m$ with $m$ zeros followed by $m$ ones, repeated indefinitely.
Read consecutive bits starting at $2m-i$ for row $i$. This control
allows an arbitrary binary source. Also, when $m=1$, the mechanical
word of slope $1/2$ already gives both rows at period two.
See the [integrated review](referee-report-pattern-synthesis.md).

[Kamae and Zamboni](https://doi.org/10.1017/S014338570200055X)
maximize the number of observed words over sets of taps. The count
$2m$ is the pattern Sturmian value. [Le, Pavlov and Schlortt](https://arxiv.org/abs/2508.13420)
classify recurrent sequences with this complexity, including rotation
and nearly simple Toeplitz examples. Here we exhibit a maximizing
arithmetic progression with specified column order and a geometric
decoder. The proofs above use neither classification nor an external
complexity bound.

## Which costs transfer?

**Installation and reading.** Use the interval test on rows
$[j+1,j+m+1)$. Once installed, these very sites support a tree of
depth $d$ exactly when $2m\le2^d$. Read the last bit and bisect the
remaining interval of candidates, reversing the comparison in the
second half. At $m=2^e$ this costs $e+1$ reads. The
[geometric lower bound](adaptive-rows.md) excludes any list of fewer
than $m$ sites even with adaptive use. [`decoder` and `Installed.depth_iff`](../../TDCSG/Tiling/PatternSynthesis.lean)
charge queries. The stride, waiting for a row and the crop containing
the sites have no quantitative upper bound here.

**Preparation and loss.** The [four-tap example](sample-plate.md)
uses a different list, $0,2,5,7$, and reorders its columns. It supplies
the same table at $m=4$ and a support for an externally prepared
[distance-two qubit](factor-leak.md). Selecting bits before preparation
differs from losing a register afterwards. On $n$ consecutive bits at
one slope, any two-dimensional logical coordinate plane has some
orthonormal pair and some site with a probability gap at least
$2/[n(n+1)]$. After erasure of that site every allowed decoder has
Bell failure at least $1/[n(n+1)]^2$ for this test.
[Quantitative loss](factor-quantitative.md)

**Shared choices.** A geometric query acts on all coincident registers.
In the [crossing tensor](crossing-power.md) the best single term of
the fixed expansion retains a fraction $4^{-\lceil t/2\rceil}$ of
the target rank in the worst of two shared cuts across $t$ copies.
Allowing the cut to vary independently per copy reduces the fraction
to $4^{-t}$. This is a rank calculation. A decoder would require
additional structure.

**Arithmetic dimension and stability.** Even with all samples fixed,
the coefficient field matters. At base 32 on modes $1+5j$, the
[Mahler chain totals](mahler-phase.md) are identifiable through
degrees 1, 3 and 15 over the complex, real and rational numbers
respectively. Count attained phase indices, their union with their
negatives, or all conjugates of the attained roots. Stability needs
a separate estimate. For [translation masks](equal-walk.md) of
residual at most $\varepsilon$ everywhere and signal mass at most $M$,
a dominant tap gives $|w_t||c(x)|^3\le\varepsilon M^2$ with sharp
constant one. Three equal moduli admit constant three, or two off
arithmetic progressions. These estimates concern a linear measurement
of a summable signal.

**Physical access.** At fivefold radius $5/2$, a supplied arrival
length $L$ and probe depth $N$ give a common transcript on an open
ball of radius $1/[550(L+N+1)^2]$. A [placed Penrose side](priced-edge.md)
can share its transport and bounded records with unused translations
whose arrival costs grow. In the [smooth logistic example](switch-growth.md),
switching separates the specified nearby pair to fixed distance in
logarithmic length, whereas pure runs require at least inverse-distance
order. At order seven a [finite cover by interval translations](interval-trap.md)
with no nonempty zero sum would force algebraicity if realized at
onset. The constructed three independent steps miss onset even after
optimizing the cuts. Each of these tests charges a different resource
from the number of bits in a table.

Two further experiments would put the costs in common units. Bound
the shortest fivefold prefix realizing the ordered table and the
smallest crop installing its sites under a specified hole condition.
Then compare loss on the full prefix with direct preparation on the
selected bits, holding the logical dimension and physical register
budget fixed.

## Replay

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.Tiling.PatternSynthesis
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean scripts/tiling/PatternSynthesis.lean
```
