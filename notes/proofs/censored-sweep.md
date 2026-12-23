# Which site deletions destroy one-erasure capacity?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $S$ be any retained subset of the complex plane. Use the
[affine register](capacity-synthesis.md) with four distinct sites per bit,
an injective placement, a separate threshold for each cut and one encoder
recoverable after loss of any one disclosed bit. The sites and grouping
may be chosen anew for each width.

**Theorem.** The following conditions are equivalent.

1. Every real affine line misses infinitely many points of $S$.
2. There are strict sweeps with distinct endpoints in $S$ of every length.
3. At every positive width $m$, one bank of $4m$ endpoints in $S$ works
   for every double occurrence walk and initial mask.
4. The logical dimension achievable in $S$ is unbounded.

Under these conditions dimension $k\ge2$ fits at width $m$ exactly when
$m\ge2k$. See [CensoredSweep](../../TDCSG/Tensor/CensoredSweep.lean),
`unlimited_iff_offLine`, `unlimited_iff_sweeps`, `unlimited_iff_banks`
and `Unlimited.fits_iff`. The [off-line bound](off-line.md) proves
necessity. Each line misses at least $4k-2$ distinct sites of any such code.

## Selecting two lists

Write $[a,b,c]=\det(b-a,c-a)$. Choose two injective lists $x_i,y_i$ in
$S$ so that for each $i<j$ only finitely many $k$ satisfy $[x_i,x_j,y_k]=0$.
If a line contains infinitely many sites, take the first list on the line
and the second off it. Otherwise take the same list twice. The secant of
any fixed pair then meets the list only finitely often.

Use the [triple colouring](orbit-sweep.md) by signs of
$$
[x_i,x_j,y_k],\qquad [x_i,y_j,y_k],\qquad \Re(y_k-x_i).
$$
The selection is a version of [Ramsey's Theorem A](https://gwern.net/doc/math/1930-ramsey.pdf#page=2).
The [Lean lemma](../../TDCSG/Tensor/OrbitSweepRamsey.lean) `SweepRamsey.extend`
retains an extra condition when selecting a homogeneous block. For every
chosen pair the same colour holds for the last index on a set belonging
to a fixed free ultrafilter. This set meets every cofinite set. Thus the
first sign cannot be zero, even if arbitrarily large finite collinear
subsets exist.

On indices $0,1,2,3$, a zero second sign puts both $x_0,x_1$ on the
line through $y_2,y_3$. A zero third sign gives $x_0,x_1,y_3$ the same
real part. Either would force $[x_0,x_1,y_3]=0$. Hence all signs are
strict. From $\max(4,4n+1)$ selected indices the existing two-block
construction gives $n$ links. Their cuts are strict, so the endpoints
are distinct. Taking $n=2m$ gives the bank by `Sweep.movable`.

## Finite line masks and central crops

**Exact robustness criterion.** Unbounded capacity survives every
deletion supported on finitely many lines iff $S$ has no finite line
cover. Indeed, failure after deletion leaves only finitely many points
off one further line. Add a line through each exception. Conversely,
a finite cover can erase everything. Two parallel lattice rows support
all banks but lose every logical dimension $k\ge2$ when one row is removed.
A circle survives every finite line mask.

For the [two-disk action](https://arxiv.org/abs/2302.12950) take closed
equal disks centred at $\pm1$, order five, $\varphi=(1+\sqrt5)/2$,
$R=\sqrt{3+\varphi}$ and $r>R$. Fix **one** seed $x$ with infinite orbit $O$. For every $\rho>0$
and every nowhere dense deletion set $D$ (its closure has empty interior),
$$
S=(O\cap B(0,\rho))\setminus D
$$
supports all banks. In fact [OrbitMeter](../../TDCSG/Walls/OrbitMeterBase.lean)
places the closed ball of radius $r-R$ about zero in the orbit closure.
A nonempty open part of the crop avoids the closure of $D$ and still lies
in the closure of $S$. No finite union of lines can contain $S$.
Countably many parallel lines can erase any orbit because the words are
countable. See [CensoredSweepOrbit](../../TDCSG/Tensor/CensoredSweepOrbit.lean),
`unlimited_sdiff_iff_not_covered`, `five_crop_iff`, `five_crop_not_covered`
and `countable_parallel_cover`.

## Two translation tests on one surviving line

Write $\zeta=e^{2\pi i/5}$. There is a single anchor $a\in S$ such that for every sufficiently large
$j$, with $d=2(\zeta-\zeta^2)(\varphi-1)^j$, all three points
$$
a+d,\qquad a+\varphi d,\qquad a+2d
$$
belong to $S$. The line through $a$ in the chord direction contains
infinitely many survivors and supports no dimension $k\ge2$. Yet the
[uniform quadratic estimate](triangle-dependent.md) holds for shifts
$d,\varphi d$ with one constant over all scales. It fails for $d,2d$ even
for strict triangles. The first address map is injective by irrationality
of $\varphi$. The second identifies $(2,0)$ and $(0,1)$. The estimate
tests signals on the plane using the displayed shifts.

In [CensoredSweepGolden](../../TDCSG/Tensor/CensoredSweepGolden.lean),
`golden_section` chooses $a$ outside the closure of $D$ with
$|a|<(r-R)/4$. [GoldenPair.replay](../../TDCSG/Walls/GoldenPairOrbit.lean)
applied to the three small labels bounds the signed word lengths **from
$a$** by $\lceil A(r)\varphi^j\rceil$. The scale cutoff can depend on the
anchor, crop radius and censor. Only the endpoints must survive. The theorem gives
neither a price from the original seed to $a$ nor a path avoiding deleted
sites. The [public checks](../../scripts/tensor/CensoredSweep.lean) combine this
result with `golden_estimates` in `simultaneous`.

The crop result leaves $r=R$ open. A separate finite-depth question is to
bound the width guaranteed at depth $N$ after deleting a given number of
lines. The homogeneous selection alone gives no such bound.
