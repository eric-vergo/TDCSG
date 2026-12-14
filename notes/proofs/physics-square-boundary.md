# Natural boundaries from optimal quantum dimensions

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [signed square census](physics-square-census.md) gives the largest
message dimension $C_k$ compatible with reading the entire projective
action. One unknown chronological word acts in parallel on $k$ ordered
six-level registers. The decoder must identify the action modulo a
common phase and preserve every logical matrix unit, including
coherences with an untouched reference. No physical register is lost
and no auxiliary system bypasses the word.

## Two results in Lean

The [public module](../../TDCSG/Physics/SquareBoundary.lean) uses
`capacity projective k` at every length. Its optimality is
`isGreatest_capacity` for the original readout predicate. Write
$\rho=\sqrt{20}$ and $b=\rho/6$.

1. The ordinary series $\sum_{k\ge0}C_k z^k$ continues meromorphically
   to $|z|<1/\rho$. Its only pole there is simple, at $1/6$, with
   residue $-1/368640$. The circle $|z|=1/\rho$ is a natural boundary,
   even for meromorphic continuation. The same boundary holds for the
   power series with coefficients $C_k-6^k/61440$.
2. The series $\sum_{k\ge9}C_k^{-s}$ converges for $\Re s>0$ and
   continues meromorphically to $\Re s>\log b/\log 6$. The poles there
   are simple at $s_j=2\pi i j/\log 6$ for every integer $j$, with
   residues $61440^{s_j}/\log 6$. The left line is a natural boundary
   for meromorphic continuation. Nine is the first length with positive dimension, with $C_9=52$.

The namespace is `TDCSG.Physics.ActionReadout.Square.Census.Boundary`.
The statements compare germs on the inside of each boundary with
arbitrary functions meromorphic at the marked point. This rules out
continuation through even a small arc. The dimensions are capacities
of the decoder. The pole tests use nonzero limits
of $(z-z_0)f(z)$ on punctured neighborhoods. Lean assigns a value
to division by zero, so the chart's point value at a pole has no
role in the residue. No distribution on actions or Hamiltonian is
assumed.

| Statement | Lean declarations |
|---|---|
| Actual series on its initial disk, then the larger disk | [original, continued, chart_meromorphic](../../TDCSG/Physics/SquareBoundarySeries.lean) |
| Simple pole and subtracted boundary | [analytic_off, residue, natural_boundary_subtracted](../../TDCSG/Physics/SquareBoundary.lean) |
| No continuation of the original chart | [natural_boundary](../../TDCSG/Physics/SquareBoundaryObstruction.lean) |
| Actual inverse powers and their continuation | [Dirichlet.hasSum, Dirichlet.meromorphic](../../TDCSG/Physics/SquareBoundaryDirichletSeries.lean) |
| Pole lattice, residues and no continuation through the line | [Dirichlet.pole_iff, Dirichlet.analytic_off, Dirichlet.residue, Dirichlet.natural_line](../../TDCSG/Physics/SquareBoundaryDirichlet.lean) |

## From ordered strings to two triangles

Measure a diagonal in quarter turns, so $d\in(\mathbb Z/4)^6$ has sum
zero. The implementation uses twice these entries in eighth-turn ticks.
A normalized character has residues $r_0=0,r_1,\ldots,r_5$ modulo four.
[Fourier inversion](../../TDCSG/Physics/SquareBoundaryFourier.lean)
counts all strings in that sector by
$$
 1024q_k(r)=\sum_d i^{-r\cdot d}\lambda_d^k,\qquad
 \lambda_d=\sum_a i^{d_a}.
$$
The power expands over ordered strings. Summing the quotient character
over the diagonal gives exactly the sector indicator times 1024.
This holds for every extension in the census, including empty sectors.

Put $\lambda=2+4i=\rho e^{i\theta}$. In the kernel, the five free
diagonal coordinates determine the sixth. The two scalar diagonals
and four copies of the fifteen patterns with two zeros and four ones
are distinct. Every other trace has squared modulus at most 16.
The [peak sum](../../TDCSG/Physics/SquareBoundaryRanks.lean)
pairs each pattern with its negative and its common shift by two.
The scalar shift changes both factors by $(-1)^k$ for every compatible
extension. It follows that
$$
 \left|1024q_k(r)-2\cdot6^k-4\Re(A(r)\lambda^k)\right|
 \le1024\cdot4^k,\qquad
 A(r)=\sum_{a<b} i^{r_a+r_b-\sum_jr_j}.
$$
A string with fewer than three occupied sites lies over one of fifteen
pairs, so at most $15\cdot2^k$ strings are removed. This includes the
empty string. Both bounds hold uniformly over the character and the
erased subgroup.

The [integer tests](../../TDCSG/Physics/SquareBoundaryHull.lean)
evaluate the fifteen phases on all $4^5$ normalized characters. Writing
$A=X+iY$, they give the two exact convex hulls by side inequalities
and witnesses. The last column lists residues in the order of the
vertices.

| Parity | Inequalities | Vertices | Witnesses |
|---|---|---|---|
| Even | $X\ge-5,\ 5\lvert Y\rvert\le2(15-X)$ | $15,-5+8i,-5-8i$ | 000000, 000033, 000011 |
| Odd | $X\le5,\ 7\lvert Y\rvert\le5(X+9)$ | $-9,5+10i,5-10i$ | 000111, 000003, 000001 |

Let $f_p(t)$ be the minimum of $\Re(Ae^{it})$ on the corresponding
triangle. The census tests *every* compatible extension against
$120C_k$ and fails for $120(C_k+1)$. Using a vertex for the upper
bound and the failed test for the lower bound yields
[an estimate at every length](../../TDCSG/Physics/SquareBoundaryCapacity.lean),
$$
 \left|C_k-\frac{6^k}{61440}
       -\frac{\rho^k}{30720}f_{k\bmod2}(k\theta)\right|\le2\cdot4^k.
$$
In particular, neither integer rounding nor the exclusion of nonfree
strings creates the natural boundary.

## Why the angular term cannot cancel

Set $S(w)=\sum_{k\ge0}f_{k\bmod2}(k\theta)w^k$. The rotation
$e^{-2i\theta}=(-3-4i)/5$ has infinite order. Otherwise its sum with
its conjugate, $-6/5$, would be an integral rational number. Every
tail of its positive powers is [dense](../../TDCSG/Physics/SquareBoundaryRadial.lean).

[Geometric averages](../../TDCSG/Physics/SquareBoundaryMean.lean)
along an irrational rotation converge to normalized circle measure
for continuous functions. For a monomial this is the geometric
series formula. The averaging operator has norm at most one, so
uniform approximation by trigonometric polynomials suffices.
Apply this to the two progressions of sampled angles separately.
At $w=t e^{-2in\theta}$ the [radial limit](../../TDCSG/Physics/SquareBoundaryModes.lean)
of $(1-t)S(w)$ as $t\uparrow1$ is
$(\widehat f_0(2n)+\widehat f_1(2n))/2$. This argument uses only
continuity of the two functions.

For a triangle, the sum of the absolute edge projections is twice
its width in that direction. Thus $2(f(t)+f(t+\pi))$ is the negative
of that sum. The even coefficients can therefore be computed using
rotations of $|\sin t|$. Its coefficient at $2n$ is nonzero for
every positive $n$. On $[0,\pi]$ the absolute value disappears.
[Integrating twice by parts](../../TDCSG/Physics/SquareBoundarySine.lean),
vanishing would force the cosine coefficient to vanish too, leaving
the impossible boundary equality $-1-1=0$.

For an [edge projection](../../TDCSG/Physics/SquareBoundaryEdges.lean)
$|\Im(w e^{it})|$, the multiplier of this coefficient is
$|w|(w^2/|w|^2)^n$. The vertical edges contribute 36 together. The
other edges use $w=8\pm20i,10\pm14i$. Pairing conjugates gives
$36+p\sqrt{464}+q\sqrt{296}$ with rational $p,q$. If this were zero
and $p\ne0$, squaring after isolating the last term would make
$\sqrt{464}$ rational. If $p=0$, it would make $\sqrt{296}$ rational.
The [noncancellation theorem](../../TDCSG/Physics/SquareBoundaryObstruction.lean)
therefore supplies a dense set of nonzero radial limits. An analytic
germ would have zero normalized limit. A meromorphic germ is analytic
at every sufficiently close distinct point, which gives the same
contradiction. The residual power series is analytic for $4|z|<1$.

## Why inverse dimensions have a natural line

Write $u_k=61440C_k/6^k-1$. Then
$|u_k-2b^kf_{k\bmod2}(k\theta)|\le122880(2/3)^k$ and
$|u_k|\le122910 b^k$. The logarithm remainder is bounded by
$|u_k|^2$ once $|u_k|\le1/2$. For $|s|\le M$ and all sufficiently
large $k$, also $|s\log(1+u_k)|\le1$. The exponential remainder is
then bounded by $|s\log(1+u_k)|^2$. Since $b^2<2/3$ the
[uniform estimate](../../TDCSG/Physics/SquareBoundaryDirichletBound.lean)
is
$$
 (1+u_k)^{-s}=1-2s b^k f_{k\bmod2}(k\theta)+O_M((2/3)^k).
$$
Before nine the relative inverse power is defined to be zero and the
finite corrections are included in the error. Writing $v=6^{-s}$ gives
$$
 Z(s)=61440^s\big[(1-v)^{-1}-2s S(bv)+E(s)\big].
$$
The error is locally normally convergent through $|bv|=1$ by a
geometric majorant and compactness for the finite prefix. The derivative
of $1-v$ at each of its zeros is $\log6$. Finally at a boundary point
$s_0$, the factor $s_0$ is nonzero and the local inverse of $w=b6^{-s}$
is $s_0-\log(w/(b6^{-s_0}))/\log6$. Any meromorphic continuation would
give one for $S$.

## Other erased phase groups

**Written deductions with a finite experiment.** The [four subgroup
classification](referee-report-census-correlation.md#four-allowed-label-resolutions)
describes the other readouts. The all-length census and uniform
sector error apply in Lean. The subgroup specializations and analytic
conclusions in this section are written arguments. The
[script](../../scripts/SquareBoundary.lean) enumerates the actual
planar permutations and normalized characters as a separate check.

For every sufficiently large length, all compatible full characters
are occupied by free strings by the uniform estimate. Consequently
all compatible restrictions are available. If $K$ denotes the order
of the restriction stabilizer, the maximizing choice must minimize
$K$ first, since the leading term is $6^k/(512K)$ and the finite
gaps between distinct prefactors dominate $O(\rho^k)$. Among tied
restrictions take the maximum of the corresponding minima of
$\Re(Ae^{it})$. Calling the result $F_p$, the optimal dimension is
$$
 C_k=\frac{6^k}{512K_p}+\frac{\rho^k}{256K_p}F_p(k\theta)+O(4^k).
$$
Uniform errors survive a minimum or maximum, even at switches.

Put $x=\cos t$ and $y=|\sin t|$. Product-one signs see the odd-site
set up to complement. The order-64 group sees the actual odd-site
set after fixing the total modulo four. Triple transitivity makes
all subsets of each size equivalent. For signs the largest even
and odd orbits have sizes 15 and 10. For order 64 the sizes are 15
and 20. These give the following stabilizers and envelopes.

| Erased group | $(K_0,K_1)$ | $F_0$ | $F_1$ |
|---|---|---|---|
| Product-one signs | $(8,12)$ | $\min(7x,-5x-8y)$ | $\min(-9x,3x-4y)$ |
| Order 64 | $(8,6)$ | $\max\{\min(7x,-x-4y),\min(3x,-5x-8y)\}$ | $\min(-9x,3x-4y)$ |

For order 64 the two even restrictions correspond to sizes two and
four. Their roles interchange for the two even lengths modulo four.
Across each orbit the extension scores are respectively
$\{7,-1\pm4i,-1\}$ and $\{-5\pm8i,-1,3\}$, with 240 characters
per orbit. For signs take the union. The two odd cases use 320
characters with scores $\{-9,3\pm4i,-1\}$. The orbitwise lists
apply to each member since the score is permutation invariant.

**Competing switches.** The order-64 even maximum is, in order of
increasing $x$ at fixed $y$, the four forms
$3x,-5x-8y,7x,-x-4y$, with switches at
$x=-y,-2y/3,-y/2$. At the middle switch the derivative jumps
*up* by $4\sqrt{13}$. The outer jumps are down by $8\sqrt2$ and
$4\sqrt5$. At $y=0,x>0$ the derivative jumps down by 8.
Thus the maximum cannot be treated as one triangle.

On each smooth arc $F''=-F$. Integrating twice by parts shows that
$2\pi(j^2-1)\widehat F(j)$ is the sum of the negative derivative
jumps times $e^{-ijt}$ at the switches. For the ordinary series take
$F_0/K_0+F_1/K_1$. At any positive even $j$ the switches with $y=0$
give a positive rational contribution, $16/8+8/12$ for signs or
$8/8+8/6$ for order 64. The other directions have rational slope,
so at these frequencies paired phases give rational multiples of
$\sqrt2,\sqrt5,\sqrt{10},\sqrt{13}$ only. The sign-group even
sloping sides have length $4\sqrt{13}$, the common odd ones
$4\sqrt{10}$. These radicals together with 1 are linearly independent.
Indeed $1,\sqrt2,\sqrt5,\sqrt{10}$ form a biquadratic basis.
If $\sqrt{13}$ belonged to that field, both independent sign changes
would take it to plus or minus itself, forcing it to be a rational
multiple of just one basis element, impossible by the factor 13.
The vertical contribution survives. Both ordinary series therefore
have the same natural circle, after subtracting the parity-dependent
geometric series.

For both intermediate groups the geometric part is
$$
 \frac{1/K_0+6z/K_1}{512(1-36z^2)}.
$$
Both poles survive because $K_0\ne K_1$. The residues at $1/6$ and
$-1/6$ are $-(1/K_0+1/K_1)/6144$ and $(1/K_0-1/K_1)/6144$.

**Inverse powers.** Start at the first positive capacity in each
intermediate model, omitting any finite zero terms. The same relative
expansion works with the two scales $(512K_p)^s$. The geometric
part is
$$
 \frac{(512K_0)^s+6^{-s}(512K_1)^s}{1-6^{-2s}} .
$$
All its poles $s=\pi i j/\log6$ survive because
$\log(K_1/K_0)/\log6$ is irrational for both $3/2$ and $3/4$ by
prime factorization. The derivative of the denominator at every such
point is $2\log6$, so the residue is the displayed numerator there
divided by $2\log6$. At the left line the two even-frequency
coefficients are real by reflection. The odd-sector coefficient
never vanishes, by its vertical contribution 8 and its irrational
edge length $4\sqrt{10}$. The complex scales have nonreal ratio
except at a discrete set of heights. Every open interval on the
line contains a smaller interval avoiding those heights and the
images of the radial test directions are dense. Hence no cancellation
can remove the natural line. Along the local inverse of a radial
segment the scales converge to their boundary values, which suffices
for this argument.

**Planar readout.** Erasing the whole diagonal gives one extension
per restriction. For each parity the 120 characters with trivial
stabilizer form a single orbit. The script counts them using the
permutations generated by the two forward letters. A short string
would have a nontrivial stabilizer fixing its character, so these
sectors contain no short strings. Eventually the optimum is exactly
the full count of one fixed character per parity, with divisor one.
The ordinary series is rational by finite Fourier inversion and
parity extraction. The inverse-dimension series continues meromorphically
to the whole plane. On each parity the relative correction is a finite
sum of decaying exponentials. Expand the inverse power through degree
$N$ in that correction. Every retained monomial sums geometrically,
and the tail on compact exponent sets is $O_M(b^{(N+1)k})$ before
multiplication by $6^{-ks}$. Increasing $N$ covers every leftward
strip, and the continuations agree by uniqueness.

## Replay and next test

    lake build TDCSG.Physics.SquareBoundary
    lake env lean scripts/SquareBoundary.lean

See the [independent review](referee-report-capacity-observer.md).
The script uses the public import, checks the optimum at nine and the
two boundary statements, prints axiom dependencies, and runs the
independent subgroup enumeration. The next formal step is to identify
the order-64 restrictions in the existing erasure API and certify
the three competing even switches. This is the case where a maximum
reverses one derivative jump.
