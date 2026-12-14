# Referee report on finite frame counts and fivefold depth near criticality

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [frame bound](critical-frame-rate.md) and the [two depth
scales](walls-zoom-scale.md) pass independent review. At order seven
Lean proves an upper error of order $k^{-1/16}$. The improvement to
$k^{-1/8}$ and the algorithm for all three infinitude radii have
written proofs. In the fivefold model Lean proves finite-depth
freezing, central separation and one explicit tangent and exit.
The matching global scale, oscillation and shrinking-patch upper
bounds have written proofs. All statements here use closed disks
at $-1,1$ and a common radius.

## A finite test at one seed

[ProjectionHeight.Path](../../TDCSG/CriticalRadius/ProjectionHeightPaths.lean)
tracks a slope and translation along forward active turns, including
the identity path. Inverses can be expanded in the same disk.
Evaluation gives the full point orbit, with at most one frame per
slope above a point. This keeps the count finite at a finite orbit
even when many frames fix the seed. At equal positive orders the
frame sets agree before taking thresholds, so the threshold index
is unchanged including $k=0$.

Write $N=\operatorname{lcm}(m,n)$, $e=\varphi(N)/2-1$, and take
$L\ge1$, $\delta=1/L$. Admissibility ensures $e\ge1$.
For equal slopes, subtracting the offsets $b/u$ gives a shift $z$.
At seeds $p+x$ and $p+x+z$ the two paths have the same endpoint
and replay at $r+3\delta$ if both perturbations have size at most
$3\delta$. This gives a reversible step within that ball.
A third small shift with an irrational coordinate in a real basis
of two small shifts would yield infinitely many distinct points
in the ball by rounding along its real relation. On a line the same
argument uses zero as the second step. Finiteness at this seed
at the enlarged radius therefore bounds the rational rank by two, and the
rank-two case has a pair independent over the reals.

The coarse labels bound the number of steps needed for a
representative **modulo the rational span**. A plateau of the
representative levels propagates along every path. Otherwise each
level must use a fresh label. This argument does not shorten a
legal path to the original frame. Telescoping the discrepancy at
each edge, then subtracting representatives, generates shifts
between different labels from short integral elements. For the
sharper bound choose the exact rational span of the shifts, which
is allowed by
[short_generators](../../TDCSG/CriticalRadius/FrameRateCompression.lean).
The auxiliary basis used by the rank lemma can contain $iv$
outside the rotation field. Only the subsequent short integral
basis enters the norm computation.

### The stronger exponent

Put $C=N(1+12B)^2$, $H=4CL^2$, $J=(2H^2)^e$.
The bracket $v\bar w-\bar v w$ is in $\mathbb Z[\zeta_N]$,
including when $i$ is outside the field. In rank two the bracket
of any pair of small shifts is a rational multiple of the basis
bracket. Thus its other conjugates are bounded by its own absolute
value times $(2H^2)^{e+1}$. It is integral by the actual paths.
Keeping the physical conjugate pair in the field norm gives a
lower bound $1/J$ on its nonzero absolute value. The same reasoning
in rank one gives $H^{-e}$ for nonzero shifts.

Take a shortest nonzero difference $z$ of length $\rho$ within
a coarse label. This minimum exists by the Lean count. In rank
two some shift of size at most $\delta$ **anywhere** in the small
shift set is nonparallel to $z$. Hence $1/\rho\le2\delta J$,
even for a label concentrated on one line. Counting distinct
brackets with $z$ and then sites along each line gives
$$
 (1+2\rho\delta J)(1+\delta/\rho)
 =1+2\rho\delta J+\delta/\rho+2\delta^2J
 \le1+6\delta^2J.
$$
The rank-one count is at most $1+\delta H^e$, which is covered
by the same bound. Multiplying by $CL^2$ gives the coefficient
$C(1+6(2(4C)^2)^e)$ at power $4e$. The same inversion as for
[upper_modulus](../../TDCSG/CriticalRadius/FrameRate.lean)
gives power $1/(4e)$ in the frame index. At seven $e=2$.
Neither this estimate nor the [lower gap](critical-mixed-frame-gap.md)
settles algebraicity.

## A mixed example at radius two

Here is an independent written nonvacuity check on
[five_ten](../../TDCSG/CriticalRadius/FrameRateExamples.lean).
Use orders $5,10$ and write vectors in the power basis
$1,\zeta,\zeta^2,\zeta^3$ with $\zeta=e^{2\pi i/5}$. In this
section $\varphi$ denotes the golden ratio. Put
$$
 v=(10,6,2,12),\qquad w=(6,4,2,8)=-\varphi v .
$$
Read words left to right, with lowercase clockwise and uppercase
inverse. The two slope-one words have the following exact maxima
of the squared pre-letter tests at each end of their domains.

| Word | Domain | Translation | First endpoint | Second endpoint |
| --- | --- | --- | --- | --- |
| `ababababaBAB` | $[w,0]$ | $v$ | $311-190\varphi$ | $101-60\varphi$ |
| `ABBABAB` | $[0,v]$ | $w$ | $7-2\varphi$ | $253-154\varphi$ |

To reproduce the calculation, multiply the displacement from the
acting center by $\zeta^{-1}$ for a clockwise left turn and by
$-\zeta^2$ for a clockwise right turn. Conjugate the multipliers
for inverse turns. Multiplication by $\zeta$ sends $(a,b,c,d)$
to $(-d,a-d,b-d,c-d)$. Complex conjugation gives
$(a-b,-b,d-b,c-b)$. Reduce squared norms $(a,0,c,c)$ to
$a-c\varphi$, and compare signs using $2\varphi=1+\sqrt5$.
All four maxima are at most $101-60\varphi<4$.

Every intermediate squared test is convex along its interval.
The two translations therefore realize addition by one on a
circle of circumference $1+\varphi$ in units of $v$, including
a choice of either branch at zero. The projected orbit of zero
is infinite. This proves $F(5,10)\le\sqrt{101-60\varphi}<2$
and supplies arbitrarily many distinct active frames at one
seed at radius two. It gives no lower bound on that first radius.

## The fixed lens and computation

The threshold $f(p)$ of a seed is finite by overlap infinitude
for large radii. It is attained by stability of finite orbits.
Replay in both directions gives the Lipschitz constant one.
For a finite frame cutoff, breadth first search needs only
the first $k+2$ vertices, hence depth at most $k+1$. This gives
a finite closed test and the same Lipschitz estimate.

At $t=\ell(p)=\max(|p-1|,|p+1|)$, trace active runs up to
the first entry into the open overlap. A run from an overlap
point on the acting rim stays on that rim. A run at smaller
acting distance can return to the opposite rim only at its
start or the reflection of that point in the real axis.
The union of the two rim lists in the guide is reflection
invariant because reflection reverses turns. A change of
acting rim without an inner run requires a double contact,
already on both lists. There are at most $4(m+n)$ overlap
sites before entry. Between them all excursions are in their
single-center cycles, of total size bounded by $4(m+n)^2$.
A shortest path to entry has no repeated point. This proves
the finite test even at tangency, where zero belongs to the
no-entry set $E$. It gives real algebraic data for
$A=\sup_{p\in E}\ell(p)$ by elimination at fixed orders.

Every seed of $E$ has finite orbit at its own $\ell$, so $A\le U$.
At $F$ the infinite seeds in the overlap are compact and nonempty.
Minimizing $\ell$ there gives an element of $E$ by replay.
For each $1\le r<U$, minimize $\ell$ on a finite orbit meeting
the overlap at $r$. Its minimizer lies in $E$ and has $f>r$.
These arguments give the minimum and maximum on the fixed
closed lens $\ell\le A$ without assuming that $E$ is closed.

At a lens sample the first successful grid radius is between
$f-3/L$ and $f+1/L$. An extremizer is within $2/L$ of a sample.
For the smallest and largest successes $a,b$ this gives
$[a-3/L,a+3/L]$ for $F$ and $[b-1/L,b+5/L]$ for $U$.
Clamping both ends of the latter interval below by two gives
the interval for $T$. On the whole-plane grid for $F$ alone,
round to the nearest lattice point within $1/L$, then round
the radius up. This gives the stated $2/L$ upper error on the
success and the count bound gives the opposite $3/L$ error.

At fixed orders the lens data are constants. Circle and square
intersections, including tangencies, add only bounded algebraic
degree per sample. The coefficients of each translation grow at
most linearly in the number of discovered frames in a fixed
power basis, since each summand is a signed root of unity.
This yields logarithmic bit heights in $L$ and polynomial
work in $L$ for exact comparisons. For exact $R_k$ the bounded
coefficients enumerate polynomially many possible pulled centers
in $k$. Solving for a circumcenter can use the two linear
equal-distance equations in $z,\bar z$ over the rotation field.
This keeps the complex center and squared radius in the field.
Only noncollinear triples enter this solve. The argument gives
no polynomial bound in the bit length of $L$ or in varying
orders. I did not implement the general radius algorithm.

## Actual words from zero

In this section both orders are five. Write $R=\sqrt{3+\varphi}$,
$E=\zeta-\zeta^2$, $\tau=\varphi-1$. A critical word that fails a
test with positive squared excess has a nonzero quadratic norm.
The star bound applies to its acting letters after idle letters
are removed. Hence [the Lean gap](../../TDCSG/Walls/ZoomScale.lean)
applies to a pre-letter site at *any* radius. Induction compares
the two paths at every prefix using a strict upper bound on the
increment. Equality in the old disk test is already active.

At the earliest changed test, the newly active turn has distance
strictly greater than the old radius. Choosing the nearest power
toward the ray away from the opposite center puts the angle
within $\pi/n$ for acting order $n$. For $n\ge3$ the distance
from the other center then exceeds even the acting distance.
The chosen power is nonidentity because the common prefix was
inside the old union. A shortest signed power costs at most
$\lfloor n/2\rfloor$ letters. At order five this puts the first
exit at most one letter after the first change. It also bounds
the first endpoint absent from the old orbit, whether or not
the old orbit filled the old union.

### Shifted branches

The Fibonacci approximation argument uses the unimodular pair
of consecutive convergents. For $j=9,15,\ldots$ the parity pattern
of $F_j,F_{j-1},F_{j-2}$ is even, odd, odd. Starting at
$\tau^2E$ after ABA, the inverse returns leave chord parameter
$\tau-\tau^j$ modulo two. The right turn then gives the stated
shift of $E$. Before the final forward return the indices obey
$2i+1<F_{j-1}$ and $i+1\le(F_{j-1}-1)/2<F_{j-2}$.
The resulting distances to the two branch cuts and the endpoints
exceed $5\tau^j/2$ apart from the initial right endpoint.

I recomputed all 32 limiting endpoint tests and both derivatives
at all eight equalities in the [branch table](walls-zoom-scale.md#the-sharp-global-transition).
For a displacement $y$ and perturbation $h$, the derivative
is $\bar y h + y\bar h$. The inward derivatives are all negative.
The least margin is $5\sqrt5/2-5$ at test five of abaBAB
at $1-2\tau$. By convexity of each squared test in the chord
parameter the whole shifted interval works once the endpoints
do. The clockwise left turn after the last return lands at
$-E+\tau^j v$ with $v=(3,2,3,2)$. Its right squared excess
is $(8-\varphi)\tau^{2j}$, and the inverse right turn exits
both old disks. The geometric ratio of successive excesses is
$\tau^{12}$. Together with the lower bound this gives first depth
of order $\epsilon^{-1/2}$ for $r=R+\epsilon$.

I replayed every test of these schedules using the integer
arithmetic above, replacing the right multiplier by $\zeta^{-1}$
for clockwise fivefold turns. The lengths exclude the final
inverse right turn. At each listed increment that turn passes
by equality and its endpoint lies outside both critical disks.

| $j$ | Length | Critical endpoint | Squared excess |
| ---: | ---: | --- | --- |
| 9 | 152 | $(-165,-9,-96,-110)$ | $36032-22269\varphi$ |
| 15 | 2770 | $(-2961,-145,-1740,-1974)$ | $11602192-7170549\varphi$ |
| 21 | 49748 | $(-53133,-2585,-31240,-35422)$ | $3735869792-2308894509\varphi$ |

The transverse AAB control worked at $k=7,13,19$ with total
lengths $37,655,11745$. The third test exceeds $R$ and the
other center's distance just after the third turn also exceeds
$R$. The replay budget uses the least qualifying Fibonacci index
in the residue class. This control needs order $\epsilon^{-1}$
letters along the chosen chord itinerary.

The separate [36-letter witness](../../TDCSG/Walls/ZoomScaleWitness.lean)
lands at $-E-\tau^6 v=(-39,-3,-22,-26)$, then at $(27,-14,23,4)$
on the enlarged inverse right turn. The displacements at depths
36 and 152 point in opposite directions. Their squared test gaps
have ratio $\tau^6$ in order of decreasing gap.

A fresh breadth first enumeration gave 26,911 distinct critical
sites through depth 153. Start from zero, try all four signed turns,
record failures and enqueue only first visits. Deduplicate using
the four integer coordinates. At depth $N$ take the minimum
positive failed squared excess over all sites at depth at most
$N-1$. The depths where a new minimum first appeared were
$3,5,22,34,37,48,109,122,153$. The two indicated sites had
minimal depths 36 and 152 and realized those records at the
next test. These are finite checks. They do not give eventual
optimality of the displayed schedule.

### Fluctuations

Writing $G_N$ for that minimum, the sharp scale gives
$G_N\asymp N^{-2}$ and the conjugate has size $O(N^2)$.
Multiplication by a power of the totally positive unit $\tau^6$
puts the physical value in a fixed compact interval bounded
away from zero. The conjugate is then bounded by the norm.
The two embeddings form a lattice, leaving finitely many
normalized gaps. The ratio at every strict drop is therefore
bounded away from one, including across the normalization
boundary. The norms are odd by reduction modulo two and vanish
modulo five by the map $\zeta\mapsto1$ into $\mathbb F_5$.
In the constructed tangent family they equal $55$.

The scaled values $N^2G_N$ have downward jumps bounded away
from zero at sufficiently late strict drops, while upward
increments tend to zero. Repeated upward crossings fill the
interval between the two distinct extreme limits. For the
inverse function, the plateau for depth $j$ runs from $G_j$
inclusive to $G_{j-1}$ exclusive. Its scaled endpoints match
the extremes of the corresponding runs up to a factor
$(j/(j-1))^2$ at the upper end. Downward crossings fill the
same interval. The one-letter bound makes the change from
test to exit depth negligible on this scale. Converting squared
increment to radial increment divides the squared-depth limit
values by $2R$.

## The shrinking patch

Take $\delta=\epsilon/100$. The first $F_j$ chord returns
approximate a uniform grid to order $1/F_j$ from any phase.
The net can approach the prescribed side of the identified
endpoint by aiming just inside that side. This supplies the
initial translation and the slope-$\zeta$ near return with
$O(1/\delta)$ letters each. The inverse left turn at $-E$
lands at $-\tau E$, on the chord. The two
[translation covers](../../TDCSG/Family/SplitChordExamples.lean)
give initial lengths at most six. A new short step uses one
old long step and the reverse of one old short step, with the
second itinerary chosen from the desired endpoint. Thus the
bounds have Fibonacci growth.

For $s_k=2E\tau^k$ with $\tau\delta<|s_k|\le\delta$, the
physical basis size is comparable to $\delta$ and the internal
one to $1/\delta$. The two embeddings and their conjugates
are four distinct evaluation points, giving an invertible
real map on the four coefficients. The comparison endpoint
from the initial translation, the appropriate power of the
near return and the inverse translation has the required
affine class. Its internal size is $O(1/\delta)$ by the word
bound. The residual translation therefore needs
$O(1+\delta|x^\star|)$ signed basis steps.

Monotone rounding keeps the path within $4\delta$ of the
segment even at simultaneous integer crossings. Its endpoints
are within $5\delta$ of $-E$, so the rounded sites are within
$9\delta$. Replaying at most three near returns before a basis
translation adds at most $3\delta$ to this error. For the
inverse part the same bound applies by starting at the desired
endpoint of the step. This fits within $15\delta<\epsilon$
of replay slack. For a fixed module displacement between
central sites the segment can be translated with the starting
point, keeping the rounding choices and the word unchanged.
A prescribed crop thus inherits common directed edge words.

For the lower count the deflated lattice basis can be chosen
with physical cell diameter below half the patch radius and
internal diameter $O(1/\epsilon)$. The covolume is unchanged
because deflation is a unit. When $N\epsilon$ is sufficiently
large, cells meeting both half-radius balls have their chosen
vertices in the two full balls, uniformly for each translate.
This gives order $N^2\epsilon^2$ per class, with the upper
bound following from separation. Choosing the product large
enough gives more than one site even in the class of zero.
Conversely the Lean singleton bound excludes every nonzero
site for small $N\epsilon$. Selection of an observed tiling
and the eventual list of record gaps remain open. For boundary
readout a useful next test is to identify which of the earliest
changes become exits in the same turn.

## Verification

Lean 4.36.0 checked all eight sources individually. The aggregate
build with the example and witness targets passed. It replayed
eight existing unused-tactic warnings in CriticalRadius/Eight.lean
and twelve in CriticalRadius/Twelve.lean. The test suite passed
4,654 checks, and PILean checked 16 animations with zero errors
and no labels closer than three pixels.

Fresh aggregate-import examples checked index zero, exclusion
of orders three and six as a pair, the sevenfold coefficient,
strictness at $k=10^{41}$, the mixed finite-seed test at radius
zero enlarged to one, and the mixed implication at radius two
with $10^{28}$ frames and $L=3$. Through the public walls import
I checked freezing at depth 36 with $\epsilon=10^{-5}$, the
central singleton at radius $1/72$ and depth 36 for arbitrary
disk radius, and inequality of the two depth-37 images at the
displayed tangent threshold.

| Defining module | Theorems | Definitions |
| --- | ---: | ---: |
| FrameRateRank | 1 | 1 |
| FrameRateCompression | 2 | 0 |
| FrameRateSeparation | 2 | 0 |
| FrameRatePacking | 2 | 1 |
| FrameRate | 6 | 2 |
| FrameRateExamples | 7 | 0 |
| ZoomScale | 4 | 0 |
| ZoomScaleWitness | 2 | 0 |

This inventory includes generated public equation theorems.
Both the axiom audit and the decoded export contained exactly
the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. Lean's default kernel accepted the
combined export from an empty environment with all 30 roots,
45,773 distinct theorems and 11,533 distinct definitions.

### Reproducing the replay

Follow the [wall recipe](referee-report-walls-orbit.md#reproducing-the-replay)
and [kind extension](referee-report-walls-star.md#reproducing-the-replay)
with the selector below. Use both theorem and definition roots for
the type checks, axiom checks and export.

```lean
  let selected (m : Name) := [
    `TDCSG.CriticalRadius.FrameRate, `TDCSG.CriticalRadius.FrameRateRank,
    `TDCSG.CriticalRadius.FrameRateCompression, `TDCSG.CriticalRadius.FrameRateSeparation,
    `TDCSG.CriticalRadius.FrameRatePacking, `TDCSG.CriticalRadius.FrameRateExamples,
    `TDCSG.Walls.ZoomScale, `TDCSG.Walls.ZoomScaleWitness].contains m
```

<details>
<summary>Downstream examples</summary>

```lean
import TDCSG
open Metric TDCSG TDCSG.CriticalRadius TDCSG.CriticalRadius.FrameRate
open TDCSG.CriticalRadius.ProjectionHeight TDCSG.Supercritical

example : threshold 7 7 0 = frameThreshold 7 0 := threshold_equal (by decide) _

example : ¬ Admissible 3 6 := by unfold Admissible; decide

example : coefficient 7 2 = 4375 * 1225000000 ^ 4 := by
  rw [coefficient, show Nat.totient 7 / 2 - 1 = 2 by decide, cells]
  norm_num

example : 0 < criticalRadius 7 - frameThreshold 7 (10 ^ 41) :=
  (seven _ (by
    rw [coefficient, show Nat.totient 7 / 2 - 1 = 2 by decide, cells]
    norm_num)).1

example : (1 : ℝ) ≤ coefficient (Nat.lcm 5 10) 2 * 3 ^ exponent (Nat.lcm 5 10) := by
  have h : Admissible 5 10 := by unfold Admissible; decide
  refine FrameRate.count (p := 0) (r := 0) (k := 1) h (by norm_num) le_rfl (by norm_num)
    (finite_orbit_of_le_one _ _ (by norm_num) (by norm_num) _) ?_
  simpa using Set.one_le_encard_iff_nonempty.mpr
    (show (frames 5 10 (closedBall 0 0)).Nonempty from ⟨(1,0), 0, .one⟩)

example {p : ℂ} (h : ((10 ^ 28 : ℕ) : ℕ∞) ≤ (frames 5 10 (closedBall p 2)).encard) :
    (orbit 5 10 3 3 p).Infinite := by
  have h' := five_ten (L := 3) le_rfl (by norm_num)
    (by rw [coefficient, show Nat.totient 10 / 2 - 1 = 1 by decide, cells]; norm_num) h
  norm_num at h'
  exact h'
```

```lean
import TDCSG.Walls
open Metric TDCSG TDCSG.Five
open scoped goldenRatio Real
example : depthImage (criticalRadius 5 + 1/100000) 36 = depthImage (criticalRadius 5) 36 :=
  critical_depthImage_freeze (by norm_num) (by norm_num)
example (r : ℝ) : depthImage r 36 ∩ closedBall 0 (1/72) = {0} := by
  apply depthImage_central_eq_singleton (by norm_num)
  norm_num
  nlinarith [Label.shortChord_sq, Label.shortChord_pos, Real.goldenRatio_lt_two]
example : depthImage (√(2011 - 1240 * φ)) 37 ≠ depthImage (criticalRadius 5) 37 := by
  obtain ⟨x, hx, h⟩ := tangential_exit_depth
  intro he
  rw [he] at hx
  obtain ⟨g,hg,rfl⟩ := depthImage_subset_orbit _ _ hx
  apply h
  apply apply_mem_diskUnion hg
  left
  simp only [leftDisk, mem_closedBall, CriticalRadius.criticalRadius_five, leftCenter, dist_zero_left, norm_neg, norm_one]
  exact (Real.le_sqrt (by norm_num) (by linarith [Real.one_lt_goldenRatio])).2
    (by linarith [Real.one_lt_goldenRatio])
#check critical_tangent_site
```

</details>
