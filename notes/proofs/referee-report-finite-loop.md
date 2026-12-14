# Independent review of finite clocks and controlled loop products

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [single-cut inverse](holonomy-finite-clock.md) and
[positive selector inverse](physics-loop-selector.md) pass review.
Lean proves the five-sample implication and the exact ambiguities
for clocks. The fixed and adaptive lower bounds have written proofs.
For loops, Lean proves attainment and optimality over positive effects
on the prepared space, and an absolute error bound from two readings.
An experiment to certify those optima is a separate question.

## From the matrix to a finite clock

1. [The reading](../../TDCSG/Continuation/ReturnResolvent.lean) starts
   with the weighted diagonal of an actual matrix inverse for $M=n+1$
   bins. At $w^p>0$ both $1+w^p$ and $1+w^{2Mp}$ are positive.
   The cleared expression is valid also at $p=0$. After reflection
   to $d=\min(a,M-a)$, dividing by $w^{Mp}$ gives the hyperbolic
   quotient with $A=-M\log w$ and $B=-(M-2d)\log w$. With
   $0<w<1$ and $0<a<M$, $0\le B<A$. This uses the continued inverse.
   Convergence of the original series of marked counts is only a
   local assertion.
2. [The exponential lemma](../../TDCSG/Continuation/FiniteClockZeros.lean)
   counts terms by indices, so repeated frequencies and zero coefficients
   cause no problem. Dividing by one positive exponential preserves
   all zeros. Two applications of Rolle lose at most two distinct
   nodes, even if witnesses in overlapping intervals coincide, since
   the consecutive gaps are disjoint. The new left coefficients
   contain a squared frequency difference. There is no sign
   constraint on the $m$ right coefficients. At $m=0$ one zero
   kills each nonnegative summand separately. In the induction step
   the original function and its first derivative each have a zero,
   so integrating back adds no free constants. Strictly more than
   $2m$ nodes is sharp in general. Expand
   $\prod_{j=1}^{2m}(e^x-j)$ for $m>0$. Its odd powers have negative
   coefficients, giving exactly $m$ terms on moving them to the right.
   The $2m$ zeros are distinct and the difference is nonzero elsewhere.
3. The three coefficients after clearing denominators are
   $u-v,g,-h$. A pair has the same weak sign, including when one
   vanishes. Thus the [sample proof](../../TDCSG/Continuation/FiniteClockSamples.lean)
   can put four terms on the unrestricted side. The ten reflected
   nodes exceed eight. Only $g\ne0$ is assumed. The limit and
   evaluation at zero identify both calibrations before cancellation.
   For calibrated readings $r,s$ at $p,2p$, the equation
   $2(r^2-s)\cosh^2(Ap)=1-s>0$ permits inversion also at $B=0$.
   The [profile proof](../../TDCSG/Continuation/FiniteClockProfile.lean)
   correctly restricts cosh to nonnegative arguments.
4. In [the equivalence](../../TDCSG/Continuation/FiniteClock.lean)
   the product equality is precisely equality of $d/M$. Together
   with $w^{2d}$ it determines $A$ and $B$, since $d>0$. Reflection
   and subdivision with the corresponding change of base remain
   invisible. For $M=dq$ one has $q\ge2$. The
   [arithmetic test](../../TDCSG/Continuation/FiniteClockArithmetic.lean)
   uses coefficients of the normalized single-cut series in $w^{2dp}$
   with the midpoint factor two removed. The three allowed $q$ are
   $2,4,6$. This test does not assume such a $q$ exists.

## Sharpness and the fourth query

I checked the comparison of the third and quarter cuts independently.
For $c=\cosh z>2$, $b=\sinh z$, substituting $z\le b$ in the
derivative estimate gives the lower bound $4b(c+1)/(2c-1)^2>b/c$.
When $1<c\le2$ the dropped term is nonnegative. This proves strict
ordering of the ratios of the positive derivative magnitudes for
the third cut. Integration on adjacent intervals gives the required
strict monotonicity of $H_3$. The quarter-cut comparison only needs
$0<H_4<1$. The derivative with respect to $c$ of
$c(2c^2+1)/(2c^2-1)^2$ has numerator $-4c^4-12c^2-1$ over
$(2c^2-1)^3$. The other factor $\tanh(z)/z$ also decreases.

Dividing the even Taylor series through degree six by exact rational
arithmetic gives the coefficients of $z^2,z^4,z^6$ as
$(-1,11/12,-301/360)$ and $(-3/2,19/8,-307/80)$.
Consequently the two $e/d^2$ values are $602/605$ and $1842/1805$.
At matched $H$, $K_4>K_3$ for small scales. For large scales the
leading correction in the ratio of the first slopes is $e^{-p_1t}$,
while the second slopes have smaller relative correction.
Thus matching $H$ shifts the third-cut scale by
$-e^{-p_1t}/(p_2-p_1)$ to first order. The corresponding increase
in $\log K_3$ dominates the unshifted difference, reversing the
strict inequality. These signs are uniform for $p_1,p_2,p_3=1,2,4$
and $8\le p_4\le16$, since all gaps stay positive and the last
argument is bounded. This verifies both the fixed-time obstruction
and the obstruction to a continuous fourth choice on the normalized
triples $(1,0,-4H)$.

For three adaptive queries the first two distinct outputs can be
chosen in decreasing order of their arguments. Matching any common
$H\in(0,1)$ for the sorted triple fixes the third output even if
it is the middle argument. Repetitions impose fewer constraints.
For a known countable set of reflected fractions, avoidance of
countably many collisions gives an exact fourth query. For rational
fractions the nested-interval search in the guide also works given
oracles supplying arbitrary precision. Nonconstant analytic functions
have only finitely many points of each level on the compact scale
intervals used there. Excluding the diagonal within one fraction
is essential. The search can choose different exponents from different
representations of the same readings. There is no implied continuous
rule on the readings or robust procedure for extracting an unbounded
denominator.

## Positive effects on the flagged code

[The labels](../../TDCSG/Physics/LoopSelector.lean) are actual tensors
in three orthogonal summands. The norms of the interference branches
square to $(1\pm x)/2$ before their common weight $1-q$.
The reference contributes $q$ to the simplex weight $p$. Only the
orthonormal tags suppress the cross-letter term of the destructive
branch. The resulting Gram has diagonal one and off-diagonal $-p/k$,
with $m=k+1\ge3$. Its eigenvalues are $1-p$ on the constants and
$1+p/k$ on their orthogonal complement.
[Realizable](../../TDCSG/Physics/SimplexDetector.lean) tests the
effects themselves on arbitrary complex superpositions. Orthogonal
right letters give exactly the maximum squared column error. Each
residual is measured in the full tensor space before any compression.

Here is a direct check of the least error. Write $u_i=a v+b w_i$ with
$a^2=(1-p)/m$, $b^2=(k+p)/m$ and $a,b\ge0$. Take $v$ along the
normalized sum when $p<1$. When $p=1$ the sum vanishes. Use the
perpendicular unit tag tensored with $X$ in the last flag, even
when $q=0$. In either case the $w_i$ form a centered regular simplex
of unit vectors in a $k$-plane, perpendicular to $v$.

For positive effects $F_i$ summing to identity, let
$Q=\sum_i\langle w_i,F_iw_i\rangle$. Each term is at most the
trace of the compression of $F_i$ to the simplex plane. Thus
$Q\le k$. Test the correct-label residual against the unit vector
$-av+bw_i$. The mixed terms cancel in the real part, giving
$$
 \sum_i\Re\langle -av+bw_i,u_i-F_i u_i\rangle
 =-ka^2+b^2(m-Q)\ge b^2-ka^2=p.
$$
Some residual therefore has norm at least $p/m$, even with leakage.

For attainment, let $mF_i$ have block
$\left(\begin{smallmatrix}1&mab\\mab&k\end{smallmatrix}\right)$
on $(v,w_i)$, zero on remaining simplex directions and identity
outside the common space. The block determinant is
$p(k-1+p)\ge0$. Centering and the simplex frame sum
$\sum_i |w_i\rangle\langle w_i|=(m/k)I$ on the plane give
$\sum_i F_i=I$. The scaled correct residual equals
$p(-av+bw_i)$. The scaled wrong output has squared norm
$p^2(a^2/k^2+b^2)\le p^2$. This also covers $p=0$ and $p=1$
without dividing by $a$. Hence the squared optimum is $p^2/m^2$.

## Inversion, cycle orientation and access

1. At $q=1/2$, $p=(3+x)/4$. The clipped
   [inverse](../../TDCSG/Physics/LoopSelectorInverse.lean) uses the
   positive square root on the full range $[1/(4m^2),1/m^2]$.
   The reciprocal slope at $x=-1$ is $4m^2$, attained in the limit
   along chords from that endpoint. The scalar minimax radius under
   deterministic noise $\varepsilon\ge0$ equals
   $\min(1,\sqrt{1+8m^2\varepsilon}-1)$ by solving the guide's
   quadratic for half the maximal ambiguous chord. The two-coordinate
   bound combines unequal absolute errors in quadrature. These are
   errors in the squared optima. A normalized phase is unstable near
   zero amplitude. The one-phase counterexample persists for a single
   fixed known diagonal unitary with four eigenvalues, as in the guide.
2. In [the tensor permutation](../../TDCSG/Physics/LoopSelectorCycle.lean)
   the coordinate reindexing uses the inverse, so the factors occur
   as $x_{\sigma(i)}$. With the inner product linear on the right,
   the phase $-i$ reads the positive imaginary part. A two-cycle
   yields a squared magnitude. In the
   [adjoint-test triangle](../../TDCSG/Physics/LoopSelectorTriangle.lean),
   the closing overlap is conjugated, giving $\alpha B|B|^2/8$.
   Recovering the real product from the reduced optimum assumes
   a fixed pair magnitude. The operator reduction has a
   [written proof](physics-cyclic-selector.md).
3. A spanning forest has $N-C$ edges, leaving $M-N+C$ fundamental
   cycles. The tree return multiplies the desired entry by positive
   magnitudes in the chosen gauge. With squared pair error
   $\eta<\gamma^2/2$, the support threshold is strict and the
   relative magnitude error is at most $d=\eta/\gamma^2$.
   A path of length $L$ can shrink the estimated denominator to
   the lower bound $\gamma^L(1-d)^L$. Entrywise estimates need not
   form a positive Gram without further processing.
4. Preparing a controlled transport requires a calibrated relative
   phase. The known permutation supplies one. Counting calls to an
   oracle for the least errors leaves the cost of learning or certifying
   optimal effects open. Direct interference statistics at zero
   reference weight answer a different measurement question. Neither
   access model follows from classical disk membership tests alone.

A next test for arithmetic clocks is whether a fourth exact query
restricted to dyadic powers always suffices with no grid cap.
For boundary reconstruction, compare the shortest available cycle
basis with a fundamental cycle basis on sparse graphs. The controlled
amplitude has a uniform absolute bound while division by path products
can amplify noise exponentially in the path length.

## Build, public clients and kernel replay

Lean 4.36.0 completed the aggregate and examples in 10,394 jobs.
The aggregate emitted eight existing unused-tactic warnings in
`CriticalRadius/Eight.lean` and twelve in `CriticalRadius/Twelve.lean`.
All nine new modules also passed individual `lake env lean` checks
without warnings. The source scan found no proof placeholders, uses
of `native_decide` or new axioms. The repository test driver passed
4,654 orbit-engine checks and checked sixteen animations with no
engine errors or gaps below three pixels.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build \
  TDCSG TDCSG.Continuation.ExitWalkExamples TDCSG.Continuation.ReturnResolventExamples \
  TDCSG.Physics.DyadicReturnExamples TDCSG.Physics.SpinMultisetExamples
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test
```

Sixteen examples passed in fresh clients.

* `import TDCSG.Continuation` matched the $3/4$ and $2/8$ cuts at
  bases $1/4$ and $1/2$ with gain $-3$, excluded a constant rival
  and a wrong numerator frequency, checked the midpoint denominator
  and a constant endpoint, and specialized the zero lemma to
  repeated frequencies and opposite signs on the right.
* `import TDCSG.Physics` gave squared optima $1/9$ and zero at
  simplex weights one and zero, recovered $i$, clipped below and
  above the reading range and checked a triangle product of $1/8$.
* `import TDCSG` gave the arithmetic conclusion from a negative-gain
  quarter fit, evaluated the two-cycle of orthogonal basis vectors,
  recovered every unit three-cycle in two dimensions by deriving both
  optimality hypotheses from `optimal_three`, and recovered zero
  from two readings of $1/16$.

| Defining module | Theorems | Definitions |
| --- | ---: | ---: |
| Continuation.FiniteClock | 6 | 1 |
| Continuation.FiniteClockArithmetic | 1 | 0 |
| Continuation.FiniteClockProfile | 6 | 1 |
| Continuation.FiniteClockSamples | 1 | 0 |
| Continuation.FiniteClockZeros | 2 | 1 |
| Physics.LoopSelector | 11 | 8 |
| Physics.LoopSelectorCycle | 8 | 3 |
| Physics.LoopSelectorInverse | 12 | 3 |
| Physics.LoopSelectorTriangle | 7 | 2 |

All 73 public roots passed `#check` and `#print axioms`. Lean warns
that the generated matcher `triangleLabels.match_1` can change on
refactoring. The printed and exported axiom sets were both exactly
`propext`, `Classical.choice` and `Quot.sound`. Lean's default kernel
accepted the 237,572,545-byte export from an empty environment.
I checked every root by name and declaration kind among 27,020
theorems, 8,088 definitions, 828 inductives, 919 constructors and
830 recursors.

Use the [export procedure](referee-report-physics-kernel.md#reproducing-the-replay)
and [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay)
with this selector and the counts above.

```lean
  let selected (m : Name) := [
    `TDCSG.Continuation.FiniteClock, `TDCSG.Continuation.FiniteClockArithmetic,
    `TDCSG.Continuation.FiniteClockProfile, `TDCSG.Continuation.FiniteClockSamples,
    `TDCSG.Continuation.FiniteClockZeros, `TDCSG.Physics.LoopSelector,
    `TDCSG.Physics.LoopSelectorCycle, `TDCSG.Physics.LoopSelectorInverse,
    `TDCSG.Physics.LoopSelectorTriangle].contains m
```
