# Independent review of Gaussian records and cyclic traces

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [record theorem](physics-heat-records.md) separates two inverse
problems. Equispaced Gaussian samples recover the squared distances
with multiplicity. Even all such samples can miss which edges meet.
On the two six-site selections a third and fourth trace together
resolve the ambiguity. A single probability of zero photons also
resolves it at every positive intensity **if the origin is calibrated
at each centroid**. These conclusions hold for the specified pair.
They give no general four-copy reconstruction theorem.

## Normalization and arithmetic

The [pair table](../../TDCSG/Continuation/MultiplicativeSpectrumObserver.lean)
has $N^2$ entries. Removing exactly $N$ diagonal ones from the
unnormalized heat sum and dividing by two gives the power sum of
the $M=\binom N2$ roots $e^{-tD_{ij}}$, $i<j$. If two visits coincide,
their off-diagonal contribution remains. For example, centering
$(0,0,1,-1)$ and scaling to root mean square one gives unordered
squared distances $0,2,2,2,2,8$. At $t=1/4$ the reading is
$(6+8e^{-1/2}+2e^{-2})/16$. I compared the Newton coefficients
from the heat samples and known product with direct multiplication
on this example, both rulers, both five-site prefixes and two points.

Centering gives $\sum_{i<j}D_{ij}=N\sum_i|Z_i|^2=N^2$.
The [formal inverse](../../TDCSG/Physics/HeatRecordRecovery.lean)
uses this product constraint in the last elementary symmetric
function. It needs no sample at $N=2$. The scale input must be
positive before normalization. The [odds identity](../../TDCSG/Physics/HeatRecordPurity.lean)
uses the odds of each individual pair at width $1/t$, then removes
the factor $e^{tR^2}$. It works on the interior and on diagonal pairs.
The finite Gram entry is the overlap divided by $N$. Multiplying by
its reverse removes the phase and gives $e^{-tD_{ij}}/N^2$.
The oscillator realization uses the exponential series and equality
of nonzero spectra for $VV^*$ and $V^*V$.

All distance weights transfer through this histogram. Complete
multiplication uses $w(0)=0$ and tests factors through $2N(N-1)$,
including their products. The continued value at zero is $-a(0)/2$
because the centered Poisson kernel uses a factor of one half.
The mixed fivefold prefix has a normalized squared distance about
$6.239$. With weight $D(3-D)$ the largest distance contributes a
nonzero alternating exponentially growing term. The Mellin argument
still works there, even though the formal Dirichlet series diverges
everywhere. Nine and twenty positive equispaced samples are sufficient
for the two [regular-reference tests](../../TDCSG/Physics/HeatRecord.lean).

## A forward block and two records

For admissible orders use the [critical ray](../../TDCSG/CriticalRadius/MixedFrameGapRay.lean)
at the first infinite-orbit radius $F$. Distinct frames with equal
slope have distinct images of the seed. Compactness and the finite
slope set therefore yield a contiguous segment giving a nonzero
translation as small as desired. Every prefix is an isometry, so
a perturbation shorter than $r-F$ preserves all strict tests at
$r>F$. The [walk theorem](../../TDCSG/Physics/HeatRecordWalk.lean)
also checks that every letter is forward. For length $L$ it chooses
the step shorter than $(r-F)/(L+1)$. The step and word can depend
on $L$. Below $F$ the finite disk group bounds the orbit sizes
uniformly, even if the starting point varies. This rules out all
lengths together. The existence of strict progressions with margins
tending to zero at $F$ remains open here.

At order five put $w=e^{-2\pi i/5}$. The left clockwise turn is
$z\mapsto wz+w-1$. Four clockwise right turns give the inverse
right turn, with multiplier $w^{-1}$. Composition adds
$v=2(1-w^{-1})$, whose imaginary part is negative. From $-17v/2$
the left test uses the input and all four right tests have the same
distance to $1$ as the output. Their common upper bound
$1+17|v|/2$ is below $21$. Replaying the 85 pre-letter distances
gave maximum $19.41377745$ at the specified radius $22$.

Both lists have the fifteen gaps $1,\ldots,13,16,17$ and squared
radius about their own means $1364/36$ in step units. Their only
possible congruences on this line fix or exchange the diameter
ends. Neither works. The oriented area phase of a Gram cycle
is zero on a line. Each exponent in $x=e^{-36t/1364}$ is half
a cyclic sum of squared integer gaps, integral by parity. I counted
all $6^k$ tuples separately at $k=2,3,4$. The second tables agree.
For the third difference, dividing by six removes the permutations
of each distinct triple after repeated-index cancellation. Thus
$P=36\Delta\operatorname{tr}\rho^3$ whereas
$Q=1296\Delta\operatorname{tr}\rho^4$ for A minus B.

Triple cumulative summation gives coefficients of $P/(1-x)^3$
summing to $-110880$, first positive at 13 and strictly negative
from 61 through its degree. Dividing this quotient by $x^{61}$
makes it strictly decreasing for positive $x$. Independent rational
interval Horner evaluation gave the following outward bounds.

| Quantity | Lower | Upper |
|---|---:|---:|
| $P(0.956807)$ | $0.000000561$ | $0.000000562$ |
| $P(0.956808)$ | $-0.000002623$ | $-0.000002622$ |
| $Q([0.956807,0.956808])$ | $-0.786900$ | $-0.786650$ |

The unique interior zero gives $t\simeq1.6729230991$. I multiplied
the complex Gram matrices from the replayed sites at this intensity
and at one and two. The third difference changes sign and the fourth
at the crossing is about $-0.0006070471$. The
[sign proofs](../../TDCSG/Physics/HeatRecordCycles.lean) and
[decoding](../../TDCSG/Physics/HeatRecordDigits.lean) give kernel
checks of the finite sums without rounding the crossing intensity.

For the vacuum, subtracting the means $44/6,50/6$ leaves uncancelled
squared radii times $1364$ of $400,1444,3364$ versus $4,2500,2704$.
Their differences of power sums through degree two vanish. At degree
three the difference is $5748019200$. The signed masses have exactly
the signs of $(x-100)(x-2000)(x-3000)$. The interpolation remainder
of $e^{-tx/1364}$ has the opposite signs, including outside the
three knots. Independently, factoring $z^4(1-z^{12})^3$ from six
times the vacuum difference for $z=e^{-t/1364}$ leaves 278 strictly
negative coefficients in $z^{12}$. Their minimum is $-3960$.
At intensity one I obtained $0.4685386043$ and $0.4880571858$.
The distinction concerns probabilities. Every photon number has
positive probability under either mixture.

## A control with identical vacuum probabilities

Fixing the radial distribution as well leaves a different ambiguity.
Here is a written check using one strict order-24 circle. Read
$A_0=\{0,1,4,6\}$ and $B_0=\{0,1,3,7\}$ together with their translates
by 12 modulo 24. These are separate eight-site selections. Antipodal
symmetry forces mean zero. Every normalized radius is one. Both
vacuum probabilities are $e^{-t}$. Modulo 12 the six folded gaps
of each base row are $1,\ldots,6$ once each. Each ordered difference
in the base lifts twice to each of its two possible differences
modulo 24. Thus the full ordered pair laws agree. The largest gaps
between consecutive occupied sites are six and five respectively,
excluding congruence.

Nevertheless the third trace separates these rows for all sufficiently
small positive $t$. Write $\zeta=e^{2\pi i/24}$ and
$F_j=\sum_{x\in S}\zeta^{jx}$ on each eight-site set $S$.
The $n$th derivative at zero of $8^3e^{3t}\operatorname{tr}\rho^3$
is the sum over $a+b+c=n$ of
$$
 \binom{n}{a,b,c}F_{a-c}F_{b-a}F_{c-b}.
$$
This follows by expanding the three adjacent overlaps. All odd
frequencies vanish, so $a,b,c$ have common parity. If two coincide,
only pair data enter. Three distinct levels first occur at $n=6$,
as permutations of $0,2,4$. Each multinomial weight is 15. The
values of $F_2^2\overline{F_4}$ are $-16\sqrt3+16i$ and
$16\sqrt3+16i$ by substitution. The sixth derivative difference
is therefore $90(-32\sqrt3)$. Direct integer expansion over
all 512 ordered triples per row, reducing modulo $\zeta^8=\zeta^4-1$, gave
$-5760\zeta^2+2880\zeta^6$ and zero at all lower orders.
Dividing by $8^3\,6!$ gives
$\Delta\operatorname{tr}\rho^3=-\sqrt3\,t^6/128+O(t^7)$.
This control uses a different pair from the twelve-site sets
with equal oriented triple counts. Whether the eight-site traces
cross at a positive intensity remains a separate test.

## Which written inverses survive approximation?

For compact line laws the two Taylor equations have even-moment
coefficients $2,3$. Before the first nonzero odd moment, a genuinely
new odd product must be a square. After choosing the sign at the
first nonzero odd index $r$, the new term at stage $k$ has index
pair $(r,2k-r)$. Subtracting $3/2$ times the first equation from
the second leaves a positive coefficient since three cross terms
are possible and cost weight eight in the binomial expansion.
I expanded the three-variable polynomial through order 16 and
checked these signs for every eligible pair. The induction gives
ordinary moments through the Taylor order used. For two weighted
supports of size at most $N$ the interpolation polynomials on their
union need degree at most $2N-1$. For $N$ equal entries Newton
identities need only degree $N$. On the circle I recomputed all
576 ordered triple counts by enumerating triples and subtracting
the first vertex modulo 24. The tables agree. Largest cyclic gaps
8 and 6 rule out a rigid motion. The common pair law fixes the RMS
scale, and closed cycle phases are translation invariant.

The five generic probes compare two independent complex seeds.
Once a hard word and its active mask are fixed the readings depend
on four real coordinates, even if the two radii can vary between
comparisons. Fixing the finite multiplicities of the probe zeros
is necessary to obtain invertible diagonal derivatives. Every
bad projection then lies in a countable union of smooth images
of dimension at most four. Two and zero real parameters give the
shared-seed and specified-seed counts. Computable choice by compact
boxes needs an effective enumeration and certified positive RMS.
An exact inverse on one countable orbit need not be continuous.

I checked the shape-space argument for $N\ge4$. On the free locus
the dimension is $d=2N-4$. Rank one and reflection strata have
dimension at most $N-2$, collisions at most $d-2$. A rotation of
order $k\ge2$ leaves at most $2\lfloor N/k\rfloor-2$ dimensions.
In the generic histogram argument the rank-one perturbations span
the symmetric matrices. A rank-two image would admit a nonzero
minor derivative in a complementary direction, a contradiction.
Preservation of the binary stars therefore forces a vertex
permutation. For full-rank readings into $\mathbb R^d$, a regular
ray avoiding the omitted image gives a compact one-manifold with
an even number of boundary points. For lower rank, local fibers
have positive dimension. Approximating the rival shape by actual
orbit sites gives the discontinuity. Comparing each attainable
reference against the full compact domain instead needs $d+1$
generic readings, since there are countably many references.

Exact collisions require more than this approximation. Translation
and complex scaling invariance make the two column relations
independent on **any** deleted pair of distinct sites. Two independent
columns can thus cover the quotient by the conjugate span, and two
remaining conjugate columns can complete a basis. Their determinant
term uses distinct fifth-root characters. At $N=4$ and rank four,
use two different regular branches and complementary two-planes.
At lower rank keep a nonsingular minor for the independent readings.
For a shared seed $1-\zeta_5$ is invertible as a real map.
Approximate from the fixed left center at the
[closed necklace endpoint](../../TDCSG/Supercritical/FiveEndpoint.lean).
Remove inactive letters before increasing the radius. Prepending
active center rotations fixes the base and sets the slopes. The
fixed slack works for every prefix and the inverse paths, allowing
the implicit solutions to lie on actual walks with skipped visits.

For bounded histories the compact closure of the normalized secants
has dimension at most four for each finite menu of hard affine
lists. At a repeated root use the coefficient coordinates. The
Newton Jacobian has nonzero diagonal entries up to signs $1$ through
$M$, so the limiting directional reading is nonzero as a function
of intensity. Compactness and the graph argument give a Lipschitz
bound in moments. No root crosses the exterior boundary of the
clusters of radius $(C\delta)^{1/M}$ during coefficient interpolation.
Each cluster contains the same count on both sides and has diameter
at most $2M(C\delta)^{1/M}$. This gives the stated bound for sorted
distances. The constants depend on the menu. This argument uses
the usual smooth stratification and dimension properties of
semialgebraic sets. It gives no uniform stability over all horizons.

## The three photon windows and the continuous optimum

The comparison allows arbitrary classical mixtures at fixed mean.
A diagonal distribution of positive mean coming from a Poisson
mixture has an infinite tail. The unrestricted minimizing ramp
has finite support. In the expansion against that ramp the mass
and mean terms cancel, leaving the **positive** excess tail
$2b\sum(n-u)_+r_n$. At integer cutoff $u$ the exact mean is
$(u-1)/3$. In the three disjoint windows, $n-d+1\ge T/2$ for
large $T$ and $d=\lfloor\sqrt T\rfloor$. The factorial ratio
is at most $e^2$. Cauchy–Schwarz on the mixing law proves the
nonnegative classical sign. The ramp has $q_{n+d}=0$ and
$q_{n-d}/q_n\le5$, giving a strict negative sum of order $1/T$.
I checked disjointness, normalization, factorial ratios and the
sign with exact rational sums at $T=100,121,256,625$.

On cells of width $T^{-1/2}$ the scaled squared error contributes
$4\|s_T-h_T\|_2^2$ and the tail coefficient is $4bT^2\to8$.
Positivity and the local Poisson lower bound control mass in unit
intervals. Gaussian bounds in the central range and exponentially
small tails outside it justify the cutoff in the local limit,
also for atoms. For the triangular trial, the gamma overshoot
bound follows by estimating the centered deviation on the event
that its magnitude exceeds $|T-a|$. The uniform $O(T^{-1/2})$
term contributes $O(T^{-1/2})$ to the squared norm over cells
up to $2T$. Only the decaying overshoot is needed in the upper
tail. Integrating by parts gives the trial constant $8/(3\sqrt\pi)$.

A compact edge perturbation permits signed corrections at two
interior densities with different means. Their combined photon
sequence has squared norm $O(T^{-3})$ by the bounds on its maximum
and absolute sum. In the smooth truncation argument
$\phi'(v-y)=(y-v)\phi(v-y)$ gives the positive sign of $w'_R f'$.
The cutoff derivative has size $O(1/R)$ and the localized first
derivative norm is $O(R^{3/4})$, so this term vanishes in norm.
Finite cost provides the necessary interval mass bound even for
singular competitors. In the first variation $v_+-(-v)_+=v$
gives the linear term $+y$. The entire potential is positive for
$y\ge0$. Its support zeros are isolated and a bounded support could
not track the ramp at negative infinity. Strict convexity and
injectivity of Gaussian convolution give uniqueness.

The reflected three-interval test uses
$e^{-25/16}>k^2/(4c)$. Completing the square gives the rational
lower bound $3281/21504$. Removing the reflected ramp up to $A$
has cost derivative $-8A(2K(0)-A/2)$. The potential at the new
atom is $2K(A-b)-b\Phi((A-b)/\sqrt2)$. With the guide's parameters
I enclosed this feasible cost in $(0.30259880336,0.30259880337)$
using Machin's arctangent formula for $\pi$, rational square-root
brackets and alternating series for the Gaussian and its integral.
The exact optimum remains open.

## Replay

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(find TDCSG -name '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean --run scripts/physics/HeatRecords.lean --check
~~~

The build completed 10,980 jobs including all 23 example modules.
The 20 unused-tactic warnings belong to the existing order-eight
and order-twelve files. The suite passed 4,654 self-tests and 16
animation checks with no pair of labels closer than three pixels.

The [script](../../scripts/physics/HeatRecords.lean) passed its stored-file
check. A second run into an empty output tree reproduced all 146,554
bytes of [plate 17](../figures/physics/17-heat-records.svg).
I inspected the 1400 by 776 rendering using librsvg. The labels,
ticks, legends and inequalities fit without visible collisions.
Independently updating the 3,200 letter choices with 75-digit decimal
turns recovered all 2,196 active dots, including their colors, within
0.01 pixel in each coordinate. The smallest absolute squared-distance
margin was above $0.00428$. This is a numerical rendering check.

Fresh clients imported [TDCSG.Physics](../../TDCSG/Physics.lean)
and [TDCSG](../../TDCSG.lean) separately. Both checked the types
and printed axioms of every public root. Seven examples covered
zero samples at two sites, a repeated site, the odds-to-Gram
pentagon test, the excluded margin and a length-17 walk at orders
five and seven, the fourth trace at a third-trace tie, and the
vacuum inequality at one. For a downstream use of `cyclic_separation`
a local `attribute [local irreducible] terms quads cubes` avoids
reducing the long lists during elaboration. Inspecting the three
generated matchers by name gives Lean's auxiliary declaration
warnings. All three were included in the replay.

Use the [empty-environment recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with [all declaration kinds](referee-report-walls-star.md#reproducing-the-replay)
and this selector.

~~~lean
  let selected (m : Name) := m.toString.startsWith "TDCSG.Physics.HeatRecord"
~~~

The six modules contributed 38 theorems and 26 definitions.
All 64 roots matched by name and kind in the 349,203,788-byte
export in format 3.1.0. Lean's default kernel accepted the export
from an empty environment. I decoded 39,786 distinct theorem names,
10,414 definitions, 974 inductive types, 1,076 constructors and
976 recursors. The decoded axioms and both clients gave exactly
`propext`, `Classical.choice` and `Quot.sound`.

The inverse on compact lines, sample counts and stability, physical
interpretation of the finite sums and continuous high-energy limit
are written arguments. No priority claim or general planar
reconstruction follows.
