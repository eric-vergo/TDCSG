# Independent review of marked returns and first exits

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [first-exit transform](holonomy-exit-walk.md) starts with the
actual selected records of the disk model. The stopping law,
its normalization, the moment transform and composition under
refinement have Lean proofs. The Brownian and arithmetic conclusions
have written proofs. I give a separate written proof of the
[exact eight-bin threshold](#the-exact-eight-bin-threshold) below.
The [refinement comparison](holonomy-exit-refinement.md) passes
both the discrete and the Brownian checks. The
[eight-bin zero certificate](holonomy-exit-zero.md) has its own
[review](referee-report-exit-zero.md).

## From the disk record to the stopping law

1. For $M=n+1$ bins the [physical coding](smoothing-tangent.md)
   uses $M+2$ in the logistic profile, positive order and
   $0<h\le1/(4096(M+2)^3)$. The selected source side at
   zero-based indices $i+j=n$ is upper in the exchanged
   coordinates. This means lower in physical coordinates at
   odd steps. The rule includes the closing edge. Every closed
   decorated path of length $2p>0$ has a unique marked lift
   by [`sidePath_periodic_seed`](../../TDCSG/Smoothing/TangentRecords.lean).
   The mark fixes the anchor, and different anchor bins are
   disjoint. Shorter periods dividing $p$ count too.
   [`recordMoment`](../../TDCSG/Physics/DyadicReturn.lean)
   sums the centered weight over these paths. At $p=0$ the
   empty paths contribute zero in total by centering. There is
   no assumption of independence for the disk motion.
2. [`firstHit`](../../TDCSG/Continuation/ExitWalk.lean) requires
   every pre-step site to lie strictly inside the barriers.
   Thus natural subtraction never truncates a left step. The empty
   word hits only at a barrier, and extending a stopped word
   destroys acceptance. The mass averages the indicator of this
   event over all $2^t$ fair words. For every $0\le j\le N$ the weight
   $B_j=1+j(N-j)$ lies in $[1,1+N^2]$. Its interior neighbor
   average is $B_j-1$. The weighted error therefore contracts
   by $z(1-1/(1+N^2))$ whenever this factor is below one and
   $z\ge0$. At $z=1$ the constant solution proves total mass one.
   This includes $N=0$ and $N=1$. No solution outside the interval
   enters the bound.
3. At $N=2M$, $j=2a$ and $w\ge0$, the substitution
   $z=2w/(1+w^2)$ gives exactly the finite inverse reading.
   The [counting series](../../TDCSG/Continuation/ReturnResolventSeries.lean)
   is needed only near $w=1$. On the small arc
   $w=(1+i\sqrt y)/(1-i\sqrt y)$ for $y>0$, the variable
   $z=(1+y)/(1-y)$ lies above one while the contraction still
   holds. The two denominators are nonzero near $y=0$.
   [`hasSum_moments`](../../TDCSG/Continuation/ExitWalkMoments.lean)
   exchanges nonnegative sums there. For the difference of the
   two series, convergence at one positive radius bounds the tail
   after extracting the constant by a constant times $y$ on the
   smaller interval. Iteration identifies every coefficient.
   The summand at order $p\ge1$ contains
   $2^p\binom{T}{p}$ with positive sign. Thus each binomial moment
   exists separately and the triangular inverse is well defined.
4. For the [refinement](../../TDCSG/Continuation/ExitWalkRefinement.lean)
   the midpoint clock substitutes $w^\ell$ for $w$. Both nested
   sums converge by the interval and midpoint theorems. At
   $\ell=0$ the fine walk and the midpoint walk have time zero,
   and for $\ell=1$ the midpoint time is one. The equality concerns
   generating functions. It does not supply a coupling of walks
   with disk orbits.

## From the finite law to the completed functions

1. For $w=e^{-x}$, replacing the step weight by
   $e^{-x^2/(2\ell^2)}$ uses $\ell\operatorname{arcosh}e^{x^2/(2\ell^2)}$
   in the hyperbolic ratio. The correction $x^3/(12\ell^2)$
   has positive sign for $x>0$. In the Brownian comparison the
   variance convention is $t$ and the exponent is $-x^2t/2$.
   Stopping at the minimum of the hitting time and a deterministic
   bound is justified, for instance, by rounding up on dyadic
   meshes. Conditional Jensen bounds the second moments of these
   stopped martingales by the second moment at the final mesh time.
   Continuity and uniform integrability therefore allow the mesh
   limit. The stopped values at the actual barrier then admit
   the stated uniform bound as the deterministic bound increases.
2. Two separate tail bounds matter. The finite mean $j(\ell N-j)$
   gives a conditional probability at most $1/4$ of surviving each
   block of $\ell^2N^2$ steps. On the early side, every interior
   doubled start is at least two units from either barrier on the
   original scale. The transform bound and $x=2/t$ give
   $2e^{-2/t}$. These bounds allow positive and negative powers
   as well as any fixed power of the logarithm. Weak convergence
   alone would give no such conclusion.
3. For the [four primitive tables](physics-return-clock.md), the
   expansion at $w=0$ uses $e^{-2nx}$ and the coefficient
   multipliers $2,1,1/2,1/2$ in order of increasing conductor.
   At modulus twelve, removing multiples of three multiplies the
   conductor-four series by $1+3^{-s}$. For $\Re s>1$ the
   two integrals against $x^{s-1}$ give the factors
   $2^{s/2-1}\Gamma(s/2)$ and $2^{-s}\Gamma(s)$.
   Duplication leaves the multiplier $d/\sqrt N$ on the completed
   function with $X=\pi\tau/(2N)$. Entireness comes from the
   exit-time tails.
4. I checked the sine and Fourier constants independently. Reflection
   and the half-period shift reduce the nontrivial averages at
   $M=10,12$ to $\sqrt5/4$ and $\sqrt6/4$ on lower-half units.
   The script reduces the sine polynomials modulo $x^M+1$,
   then modulo $\Phi_{20}$ or $\Phi_{24}$ at those two sizes.
   It checks the squared magnitude at one and the signs relative
   to that entry. Positivity at one supplies the square-root sign.
   For $M=8$ the two cuts have unequal weights. The script clears
   $\sin(3\pi/8)$ before comparison. The coprime test at $3,5$
   is stronger than the square test shown on the plate.
5. With Fourier phase $-2\pi i u\xi$, transforming
   $e^{-2\pi n|u|/\sqrt N}$ gives
   $n\sqrt N/(\pi(n^2+N\xi^2))$. The sum can be transformed by
   dominated convergence using bounded partial sums of the table,
   including when evaluating the transform at zero. An independent
   sine expansion in the spatial coordinate at $r=2a$ gives the
   identical series. The endpoint jump is harmless at every
   interior cut. This proves self-reciprocity before any use of
   a functional equation. Tonelli gives the inverse square-root
   moment at zero and permits the Gaussian transform at other
   frequencies. Polynomial approximation identifies the two
   measures on $[0,1]$. Under the tilt by $X^{-1/4}$, symmetry
   of $\log X$ allows either sign in the frequency. The zero
   certificate for the nonmultiplicative table does not locate
   zeros of the primitive character series.

## Divisible laws and binary tests

1. In the [finite factorization](holonomy-exit-walk.md#6-which-clocks-split-into-independent-sums),
   the Chebyshev factors have positive squared-cosine parameters
   below one. An odd polynomial's root at zero contributes no
   factor after removing the minimum time. At $M=10$ cancellation
   removes the fifth angle and at $M=12$ it removes the third
   and ninth. The ordered remaining denominator angles bound the
   numerator angles from below. The eight-bin control satisfies
   $1<4/3<A<2$, $3<4$ and $5<8-A$. Hence the normalized log
   coefficients are nonnegative and summable in every case.
   The midpoint law works even at odd cell length. Under refinement
   each Poisson jump acquires its own independent sum of midpoint
   durations. The deterministic part also becomes a sum of
   divisible midpoint laws. For fixed root order, the nonnegative
   convolution roots are tight by comparison with the corresponding
   full sum.
2. For [two starting distances](holonomy-exit-walk.md#7-what-a-time-threshold-preserves),
   the two-step matrix has a last subdiagonal of $1/2$ at an even
   midpoint and a final diagonal of $3/4$ when the central pair
   merges at odd size. At $M=2,3$ the sole transient state has
   absorption probabilities $1/2,1/4$ respectively. Tridiagonality
   confines potentially negative two-row minors to principal
   adjacent pairs. Their diagonal products dominate. Ordered
   minors of the two hit columns are then nonnegative by the
   determinant expansion. If a later column gave strictly greater
   mass to the closer start after giving strictly less in an earlier
   column, this would give a negative minor, even allowing zeros.
   Total mass one forces a crossing. The early and late groups
   therefore retain the full overlap.
3. The [flag budget](physics-flag-budget.md) applies after grouping
   into finitely many outcomes and building the orthogonal visible
   letter blocks. The common success matrix at equality is forced
   to be diagonal because each saturated diagonal leaves a zero
   row of a positive residual. At four bins the masses at time
   four tie at $1/8$. Thus both thresholds attain $3/4$ with
   sufficient dimensions. Their success matrices have ranks one
   and two, respectively, and the residual ranks are both one.
   With only one success and one failure direction, the second
   threshold requires both residual determinants to vanish.
   Solving the two linear equations gives squared amplitudes
   $3/64$ and $35/64$. Their sum $19/32$ is attainable and
   strictly below $3/4$. The time distributions determine these
   diagonal preparations, with no information about phases that
   have been discarded.
4. I checked all 717,784 ordered two-by-two minors of the folded
   kernels for $2\le M\le48$, using integer transition counts.
   For all 4,324 ordered pairs $i<j$ I checked single crossing
   through time 120 and the determinant sign for adjacent time
   columns. The first possible hit time from $2i$ is $2i$, with
   one shortest path or two at a midpoint. This also verifies
   the triangular reconstruction and the even-size loss of rank
   modulo two for the integer count matrix. For three logical
   letters a next test is whether pairwise optimal time cuts also
   minimize the total budget of the common success matrix.

## The exact eight-bin threshold

Here is an additional result for the **discrete** time $T$ at
$M=8$, with initial positions $2,6$ chosen in proportions $1:b$
for finite $b\ge0$. A law is infinitely divisible under addition on
$\mathbb R$ if for each positive integer $m$ it is the law of a sum
of $m$ independent identically distributed real variables. Put
$u=(1+b)/16$. Then
$$
 T\text{ is infinitely divisible}\quad\Longleftrightarrow\quad u\le u_*,
 \qquad 2u_*^3-9u_*^2+6u_*-29/256=0,
 \qquad 3/4<u_*<79/100 .
$$
The critical ratio $16u_*-1$ is about $11.625318$.
This statement concerns one finite grid. The Brownian law and
the logarithm of an exit time are distinct questions.

**Reduction to coefficients.** The variable $V=(T-2)/2$ takes
nonnegative integer values and has a positive atom at zero. Shifting
and rescaling preserve divisibility on $\mathbb R$. In any
decomposition of $V$ into independent copies every summand must be
nonnegative almost surely, since otherwise all could be negative
simultaneously. The probability that all are zero is positive.
Fixing all but one at zero then forces each summand to be
integer-valued. Normalize the generating function by its constant,
$G(y)=\mathbb E y^V/\Pr(V=0)$. For an $m$th root the corresponding
series must equal the formal root $G(y)^{1/m}$ with constant one.
Its coefficients are nonnegative. Since
$m(G^{1/m}-1)\to\log G$ coefficient by coefficient, every
$D_r=r[y^r]\log G$, $r\ge1$, must be nonnegative. Conversely,
if $D_r\ge0$ and $\sum D_r/r<\infty$, exponentiation and
normalization at one give the generating function
$\exp(\sum_{r\ge1}(D_r/r)(y^r-1))$. Take independent Poisson
counts of jumps of size $r$ with means $D_r/(mr)$. The total
number of jumps is finite almost surely, and $m$ copies of their
sum have the required law.

**Explicit rational function.** Use $z=\sqrt y=1/\cosh x$ in
the two-cut formula. Write $c_k=\cos^2(k\pi/16)$ for
$k=1,3,5,7$. Then
$$
 G(y)=\frac{(1-y/2)(1-y+uy^2)}
              {\prod_{k=1,3,5,7}(1-c_ky)} .
$$
Indeed $\cosh(6x)+b\cosh(2x)=\cosh(2x)(4\cosh^2(2x)-3+b)$
and $\cosh(2x)=2/y-1$. The polynomial
$y^4\cosh(8x)/128$ has constant one and the four indicated
roots $1/c_k$ by the cosine multiple-angle formula. The removed
factor in $\mathbb E z^T$ is $y/(4(1+b))$.
Let $\lambda_\pm$ be the two roots of $X^2-X+u=0$. Thus
$$
 D_r=\sum_k c_k^r-2^{-r}-S_r,\qquad
 S_r=\lambda_+^r+\lambda_-^r,\quad
 S_0=2,\quad S_1=1,\quad S_r=S_{r-1}-uS_{r-2}\ (r\ge2).
$$

For $1/16\le u\le1/4$ the roots are real. By convexity their
power sum is largest at the widest separation, $u=1/16$.
There the two roots and $1/2$, in decreasing order, are
$\cos^2(k\pi/12)$ for $k=1,3,5$. Each is strictly below the
corresponding $c_k$. This gives $D_r>0$.

For $u\ge1/4$ use the recurrence above. For $1\le r\le7$,
$\sum_k c_k^r=4\binom{2r}{r}/4^r$. Expand the cosine power in
complex exponentials and average over all eight odd multiples
of $\pi/16$ below $\pi$. Only its constant term survives.
This gives

| $r$ | $D_r$ |
| ---: | --- |
| 1 | $1/2$ |
| 2 | $1/4+2u$ |
| 3 | $1/8+3u$ |
| 4 | $1/32+4u-2u^2$ |
| 5 | $-3/64+5u(1-u)$ |
| 6 | $-29/256+6u-9u^2+2u^3$ |
| 7 | $-87/512+7u(1-u)^2$ |

On $[1/4,1]$ the cubic first increases then decreases, since
its derivative is $6(1-3u+u^2)$. It is positive at $1/4$
and $3/4$, negative at $79/100$ and one. Thus $D_6$ excludes
$u_*<u\le1$ and $D_5$ excludes $u\ge1$. Each other row
takes its minimum on $[1/4,79/100]$ at an endpoint, where both
endpoint values are positive.

For the higher orders take $1/4\le u\le79/100$. Then
$|\lambda_\pm|=\sqrt u$, $c_3>1/2$ and $c_1>24/25$.
The last bound follows from
$\cos(\pi/8)=\sqrt{2+\sqrt2}/2>23/25$.
At $r=8$, if $u\le3/4$ then $S_8\le 2(3/4)^4$.
Otherwise $S_8=(1-4u+2u^2)^2-2u^4\le 1-2(3/4)^4$.
Both bounds are below $(24/25)^8$. For $r\ge9$,
$$
 S_r\le 2u^{r/2}<(24/25)^r,
 \qquad 4(79/100)^9<(24/25)^{18}.
$$
This proves the remaining signs. In the entire permitted interval
all bases have absolute value strictly below one, ensuring the
summability required above. At the excluded ratio $b=63$ the
fourth coefficient $D_4/4$ is $-511/128$.

## The change at the first refinement

For the [separate mixture with weights one and twelve](holonomy-exit-refinement.md)
I checked the following points.

1. $D_6=-219/2048$ at $u=13/16$. The power sums through order
   eleven include two extra terms from $e^{\pm16i\theta}$,
   both negative at the sampled angles starting at order eight. I checked all eleven values.
   At order twelve $2(\sqrt{13/16})^{12}<(24/25)^{12}$ and
   the ratio decreases thereafter. The proof needs the order
   eleven check separately. The crude bound using $24/25$
   fails at that order.
2. The minimum fine time is $2\ell$. A coarse time $2+2k$ uses
   $2+2k$ midpoint durations, so the variable in $G$ is the
   **square** $P$ of the midpoint transform. The ratio $P/y^\ell$
   restores the initial two durations and removes the minimum.
   Positivity and $P(1)=1$ justify absolute convergence for
   the composed log series at one. At the nearest pole, using
   $Y(t)=C_\ell(\cos\theta/\sqrt t)$ gives
   $-Y''(1)/Y'(1)=3/2+\cot^2\theta/2$. Thus the sign and
   normalization of the residual mean agree with the guide.
3. In comparing $b_6$ to $b_5$, first replace $Z_5$ by $Z_6$
   in the denominator binomial before bounding the ratio.
   This can only decrease the denominator. For the large-degree bound
   the product of positive parts is convex and gives exactly
   zero at every negative integer. After Jensen's inequality
   its center is at least $n-16\ell^2/9$. Pairing opposite
   offsets loses at most $140/56^2$ of the product at zero
   offset. Even replacing $\pi^4$ by $81$, the lower bound for
   $b_8/b_6$ exceeds $0.223$. At $\ell=2$ the needed ratios
   are bounded by $153/55$ from above through degree 28 and
   $68/39$ from below starting at 29. These comparisons more
   than offset $|D_6|/6$. Thus the normalized fine log
   coefficients are all nonnegative.
4. As a separate check I propagated integer walks with initial
   counts one and twelve at sites $2\ell$ and $6\ell$.
   Let $h_k$ count hits at time $2\ell+2k$. Since $h_0=1$,
   form $d_n=nh_n-\sum_{j=1}^{n-1}d_jh_{n-j}$. The logarithmic
   coefficient multiplied by $n$ is $d_n/4^n$. Through order
   512 for every $1\le\ell\le16$, the only nonpositive
   value among 8,192 checks occurred at $\ell=1,n=6$.
5. In the Brownian product, pairing the two opposite real
   shifts of $\cosh(2x)$ and normalizing at zero gives the
   conjugate factors indexed by $r\pm is$. For $z=x^2/2$
   the scale in $1+z/(cp^2)$ is $c=\pi^2/512$. The integrated
   absolute sum after weighting is at most
   $(z/c)\sum_p 1/\Re(p^2)$ counting both signs of the imaginary
   part. This justifies the integral for the logarithm without
   any branch choice away from the positive real $z$ axis.
   For $j\ge1$ each of the three denominator exponentials
   dominates its assigned numerator contribution. At $j=0$
   and $t\ge1/6$, $2(1-e^{-1/6})\ge11/36>9/(11e)$.
   On the middle interval the phase lies between $2/3$ and
   $3\pi/2$, with cosine below $4/5$. For the short interval
   $e^{151/72}<(11/4)^2(10/9)<85/9$ verifies the last
   comparison with the spare term of block one. The resulting
   nonnegative jump measure has finite first moment, so
   the independent sums on dyadic intervals converge almost
   surely. This continuous proof also agrees with weak convergence
   of nonnegative convolution roots.

## Independent computations and plate

* I enumerated all step words through length twelve, for every
  interval length from zero through twelve and every starting
  site. All 1,183 first-hit counts agreed with a recurrence
  propagating only interior survivors. Separately, I compared
  3,500 centered diagonal sums against the binomial transform
  for $1\le M\le25$, all cuts and $1\le p\le10$. For
  $B_k(j)=\mathbb E_j\binom{T}{k}$, start with $B_0=1$.
  For $k>0$ impose zero boundary values and solve
  $2B_k(j)-B_k(j-1)-B_k(j+1)=B_{k-1}(j-1)+B_{k-1}(j+1)$
  by summing first differences. At the four-bin quarter cut
  the first three binomial moments are $12$, $142$ and $1720$.
  The diagonal vectors at lengths two, four and six are
  $(13,9,5,1)$, $(309,221,101,13)$ and $(7769,5581,2497,309)$.
* The [script](../../scripts/continuation/ExitWalk.lean) tests through
  sixteen bins and period six. For the eight-bin test its
  normalized probabilities are affine in $b$ after removing
  the initial mass. The recursion for $yG'/G$ gives coefficients
  of degree at most their order. Thus the eight evaluations at
  integers zero through seven suffice for the first seven rows.
  The separate check at $63$ returns $-511/128$.
* The [plate commands](../figures/physics/README.md#reproduce-and-inspect)
  passed. I regenerated [plate 14](../figures/physics/14-exit-walk.svg)
  in a scratch directory and compared it byte for byte. Unknown,
  repeated and extra arguments failed. A one-byte change to the
  scratch SVG failed verification, and regeneration restored
  the identical file. I checked the XML, title and description,
  all 49 occupied sites, 72 directed steps, boundary labels
  and probability table against direct enumeration. At step
  twelve, 132 paths end at zero and 100 at eight. The rendered
  $1400\times804$ plate has legible labels on both panels.
  The final table explicitly concerns the scaling limit.

## Build, downstream clients and kernel

Lean 4.36.0 built the aggregate and examples in 10,374 jobs.
The build printed the existing eight unused-tactic warnings in
`CriticalRadius/Eight.lean` and twelve in `CriticalRadius/Twelve.lean`.
All four exit-walk files also passed individual `lake env lean`
checks without warnings. I found no proof placeholders,
uses of `native_decide` or new axioms in them. The repository
test driver passed 4,654 self-tests and checked sixteen
animations without engine errors or gaps below three pixels.
Those tests cover the orbit engine and animations.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build \
  TDCSG TDCSG.Continuation.ExitWalkExamples \
  TDCSG.Continuation.ReturnResolventExamples TDCSG.Physics.DyadicReturnExamples
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test
```

Twelve additional examples passed in fresh clients. With
`import TDCSG.Continuation` I checked a right hit, rejection of a
path returning after an earlier hit, rejection of a path starting
at a boundary and moving back, normalization at zero width, the
one-edge boundary solution above one, the interior value $101/99$
at $N=3,j=1,z=101/100$, and the reflected third count $3730$.
With `import TDCSG` I checked $68/257$ for $w=2$ at the reflected
quarter cut, the endpoint generating function at zero, refinement
of an odd interval by five and by zero, and the four-bin physical
lift at order five and the maximal allowed width.

| Defining module | Theorems | Definitions | Inductives | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| ExitWalk | 23 | 7 | 1 | 1 | 1 |
| ExitWalkMoments | 6 | 1 | 0 | 0 | 0 |
| ExitWalkRefinement | 3 | 0 | 0 | 0 | 0 |

All 43 public roots passed `#check` and `#print axioms`. Selection
by defining module includes generated equations for `Fin.consEquiv`
and `recordMoment`. Lean warns that the generated matcher
`firstHit.match_1` can change on refactoring. The printed and
exported axiom sets both contained exactly `propext`,
`Classical.choice` and `Quot.sound`. The default Lean kernel
accepted the 161,797,604-byte export from an empty environment.
I checked every root by name and kind among 21,651 theorems,
6,918 definitions, 762 inductive types, 839 constructors and
764 recursors.

Use the [export procedure](referee-report-physics-kernel.md#reproducing-the-replay)
and [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay)
with this selector and the counts above.

```lean
  let selected (m : Name) := [
    `TDCSG.Continuation.ExitWalk, `TDCSG.Continuation.ExitWalkMoments,
    `TDCSG.Continuation.ExitWalkRefinement].contains m
```
