# What a finite disk record determines

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For orders $m,n\ge3$ with least common multiple five or at least seven,
at every radius above the first infinite-orbit threshold a single
strictly active walk admits two selections of six sites with identical
Gaussian readings at **all** positive widths. They give the same
formal coefficient sequence for every distance weight. At the same positive width,
the third and fourth traces of a calibrated coherent-state mixture
always distinguish the selections jointly. Either the third trace
already differs or its unique crossing forces a fourth-trace gap.
With a calibrated origin at the centroid, even a single vacuum
probability strictly separates these two preparations at every
positive intensity.

There is a sharp distinction between determining the distribution of
pair distances and recovering the sites. For the first problem we give
an explicit finite inverse and compare it with five generic probes.
For the second, on a line, the full second and third traces together
determine any compact probability law up to isometry. On a circle even
the oriented triple counts can agree. None of these measurements
records the order of the visits.

[Lean entry point](../../TDCSG/Physics/HeatRecord.lean) ·
[Experiment](../../scripts/physics/HeatRecords.lean) ·
[Plate 17](../figures/physics/17-heat-records.svg)

![A fivefold prefix orbit and two selections of a separate translation walk](../figures/physics/17-heat-records.svg)

## The measurement and its inverse

Place the centers at $-1,1$. A hard disk letter rotates clockwise by
$2\pi/m$ or $2\pi/n$ about its own center when active and fixes the
exterior. Record $N$ visits, allowing repetitions and skipped steps.
Subtract the centroid and divide by the positive root mean square
(RMS) radius. The resulting complex sites $Z_i$ have mean zero and
mean squared radius one. Write
$$
 D_{ij}=|Z_i-Z_j|^2,\qquad
 \mu=N^{-2}\sum_{i,j}\delta_{D_{ij}},\qquad
 E_t=\int e^{-tD}\,d\mu(D).
$$
The **histogram** in Lean keeps one copy per $i<j$, including zeros
from repeated visits. Given $N$, this and $\mu$ determine each other.
If all sites are distinct $N$ itself is $1/\mu(\{0\})$. Repeating
every entry equally often leaves $\mu$ unchanged.

**Explicit recovery (Lean).** Set $M=\binom{N}{2}$. For any $t>0$ the
readings $E_{jt}$ for $1\le j<M$ determine the histogram. Indeed
$\sum_{i<j}D_{ij}=N^2$ by centering. The $M$ positive numbers
$u_{ij}=\exp(-tD_{ij})$ therefore satisfy
$$
 \sum_{i<j}u_{ij}^k=(N^2E_{kt}-N)/2,\qquad
 \prod_{i<j}u_{ij}=e^{-tN^2}.
$$
Newton's identities give the elementary symmetric functions of orders
$1,\ldots,M-1$ from these sums. The product supplies the last one.
Take the multiset of roots of the resulting monic polynomial and
apply $-\log(u)/t$. The proof in
[HeatRecordRecovery](../../TDCSG/Physics/HeatRecordRecovery.lean)
uses `expect_pairDistance`, proves the passage from ordered pairs to
the upper triangle, and identifies the roots by Vieta's formula.
It proves equality of histograms iff the samples agree. No assumption
of distinct roots enters. At $N=2$ no sample is required.

**Two instruments.** With reference radius $R$ the calibrated logistic
reading on a separate copy of a pair separation is
$$
 U=(1+\exp(t(D-R^2)))^{-1},\qquad
 e^{-tR^2}\frac{U}{1-U}=e^{-tD}.
$$
Take the odds before averaging. In the [marked exterior experiment](walls-spin-odds.md)
the odds are inside the unit disk only on the exterior. The real
identity here also applies at zero and inside. On the other instrument
prepare the coherent state of amplitude $\sqrt t\,z$, with entry
$e^{-t|z|^2/2}(\sqrt t\,z)^n/\sqrt{n!}$ at photon number $n$.
Summing the exponential series gives overlap
$$
 K_t(z,w)=\exp\{t(\bar z w-(|z|^2+|w|^2)/2)\}.
$$
Put these states divided by $\sqrt N$ in the columns of $V$. The
mixture $\rho=VV^*$ and Gram matrix $G=V^*V$ have the same nonzero
eigenvalues. The mean photon count is $t$. Since
$K_t(z,w)K_t(w,z)=e^{-t|z-w|^2}$, purity is
$\operatorname{tr}\rho^2=\operatorname{tr}G^2=E_t$.
[HeatRecordPurity](../../TDCSG/Physics/HeatRecordPurity.lean)
checks the finite Gram and odds identities using the actual
`Exterior.SpinOdds.odds`. The oscillator interpretation is written.
The disk word supplies classical sites for a preparation.

### Arithmetic consequences

Let $T_k$ be the Chebyshev polynomial with $T_k(\cos u)=\cos ku$.
For every weight $w$ the entire sequence
$$
 a(k)=\int w(D)T_k(1-D/2)\,d\mu(D)
$$
follows by applying the histogram to this function.
`reading_eq` identifies the library sequence and `complete_iff_test`
transfers its [finite multiplication test](holonomy-multiplicative-spectrum.md)
to any reconstruction. For $w(0)=0$, check $a(1)=1$ and
$a(jk)=a(j)a(k)$ for both factors from $1$ through $2N(N-1)$.
These finitely many checks are equivalent to complete multiplication
on positive integers. The cutoff applies to the factors, so the
largest coefficient index can be $4N^2(N-1)^2$.

The centered generating germ is rational,
$$
 H(q)=\tfrac12\int w(D)
  \left(\frac{1-q^2}{(1-q)^2+qD}-1\right)d\mu(D)
      =\sum_{k\ge1} a(k)q^k .
$$
For $D>4$ the nearest pole may be inside the unit circle. The real
ray $q=e^{-u}$, $u>0$, still works. For $D>0$ the fraction is
$\sinh u/(\cosh u-1+D/2)$. When $w(0)=0$, the integrand for $H$
is analytic near $u=0$ and $H(e^{-u})$ decays at infinity. Subtract
Taylor polynomials at zero in the Mellin integral with measure
$u^{s-1}du$. Dividing by $\Gamma(s)$ cancels the possible simple
poles at nonpositive integers, giving an entire function with value
$-a(0)/2$ at zero. This written continuation makes no assumption
that the ordinary Dirichlet series converges in a half-plane when
the coefficients grow exponentially.

For a regular pentagon take $w(D)=D(3-D)$. Each anchor sees
$0,3-\varphi,3-\varphi,2+\varphi,2+\varphi$ with
$\varphi=(1+\sqrt5)/2$. The two nonzero weights are $\sqrt5$ and
$-\sqrt5$. Hence $a(1),\ldots,a(5)=1,-1,-1,1,0$ periodically.
The [circle test](walls-chord-observer.md) also recognizes regularity
by the value at zero, with the corresponding cubic character weight
at seven. `five` and `seven` transfer these tests directly from a
regular reference using nine and twenty heat samples respectively.
These explicit budgets are sufficient. The prime-order converse from
complete multiplication for the specified nonprincipal even character
uses an additional [geometric argument](holonomy-multiplicative-spectrum.md).

## Equal pair readings on one strictly active walk

**Physical construction (Lean).** Take $m,n\ge3$ with
$\operatorname{lcm}(m,n)=5$ or at least seven. Let $F$ be the first
common closed radius with an infinite orbit. For every $r>F$ and
$\varepsilon>0$ there exist a site $x$, a nonzero $v$ shorter than
$\varepsilon$ and a single forward word $W$ acting as $z\mapsto z+v$
with every letter strictly active throughout $B(x,r-F)$.

Use the [critical ray](../../TDCSG/CriticalRadius/MixedFrameGapRay.lean)
of distinct affine frames $z\mapsto u_i z+b_i$ with active forward
steps at a seed $p$ and radius $F$. The images of $p$ lie in a compact
union of disks. A convergent subsequence contains two terms arbitrarily
close with the same slope, since $u_i^{\operatorname{lcm}(m,n)}=1$.
Their difference $v$ is nonzero by injectivity of the frames. The
**contiguous forward segment** between them has slope one. A
perturbation of the first image by less than $r-F$ changes every
intermediate site by the same distance. Thus all tests pass strictly.
Choosing $|v|<(r-F)/(L+1)$ gives the sites $x+jv$ for $0\le j\le L$.

Conversely, arbitrarily long such progressions at one radius rule out
a finite disk group, whose cardinality bounds all orbit sizes.
[HeatRecordWalk](../../TDCSG/Physics/HeatRecordWalk.lean) proves
`progression` and `margin_iff` for mixed as well as equal orders.
Precisely $r>F$ permits arbitrary lengths at a common smaller radius.
A strict word at each length with *shrinking* margins at $F$ remains
a different question.

**Six sites.** Select the following block indices from $L=17$,
using [Gary S. Bloom's counterexample to Piccard](https://doi.org/10.1016/0097-3165(77)90013-9)
(*Journal of Combinatorial Theory A* 22, 1977, 378–379),
$$
 A=(0,1,4,10,12,17),\qquad B=(0,1,8,11,13,17).
$$
These are different even after reversing about $17/2$. The endpoints
are the unique diameter pair, so the records are noncongruent.
In step units both distance lists contain $1$ through $13$, then
$16,17$, once each. Their squared sums are $1364$ and both squared
RMS radii are $1364/36$. All readings of the pair law agree. A
labelled distance matrix would distinguish them immediately.

For a deterministic example at order five write $A,B$ also for the
left and right clockwise letters. Put $\zeta=e^{2\pi i/5}$,
$v=2(1-\zeta)$, and start at $-17v/2$. The block $ABBBB$ applies the
left rotation then the inverse right rotation. Its endpoint is $z+v$.
The left test uses the block input. Each right test has the same
radius as the block output about $1$. Both are at most
$17|v|/2+1<22$ since $|v|=2\sqrt{3-\varphi}$. The two lists refer
to ends of whole blocks, including the initial site.

### A third-trace crossing and the fourth-trace gap

Write $x=e^{-36t/1364}$ after normalization. The overlap of two
centered collinear sites at indices $a,b$ is $x^{(a-b)^2/2}$.
For $S=A,B$,
$$
 6^k\operatorname{tr}\rho_S^k=
 \sum_{i_1,\ldots,i_k\in S}
 x^{\frac12\sum_j(i_j-i_{j+1})^2},\qquad i_{k+1}=i_1 .
$$
The exponent is integral since a square agrees with its base modulo
two. At general planar sites a polygon contributes also the phase
$e^{2it\,\mathrm{area}}$ with oriented area. A cycle joins edges
sharing indices. Averaging individual edges first loses that information.

Let $\Delta$ mean $A$ minus $B$. Put $P=36\Delta\operatorname{tr}\rho^3$
and $Q=1296\Delta\operatorname{tr}\rho^4$. For the third power the
terms using at most two indices cancel. Each increasing triple of
successive gaps $a,b$ contributes once to $P$ at $a^2+ab+b^2$ with
the appropriate sign. For $Q$ use all $6^4$ ordered cycles per record.

[HeatRecordCycles](../../TDCSG/Physics/HeatRecordCycles.lean) and
[HeatRecordDigits](../../TDCSG/Physics/HeatRecordDigits.lean)
check the following integer certificates and their consequences.

1. Encode each exponent list as a sum of powers of $4096$. There
   are at most $1296$ terms, so no digit carries. `decode` proves
   extraction by shifting all positive exponents down one.
   `cube_eq` and `fourth_eq` relate the polynomials to the full
   ordered sums. Pair equality is `pair_agreement`.
2. Taking three cumulative sums of coefficients of $P$ yields
   $P/(1-x)^3$. The first nonzero entry is positive at $13$,
   the first negative at $61$, and all remaining nonzero entries
   are negative. Multiplication back verifies the factorization.
   Dividing by $x^{61}$ gives a strictly decreasing function on
   $(0,1)$. The formal proof uses the corresponding Horner inequalities.
3. Put $l=0.956807$, $h=0.956808$. Horner evaluation gives
   $P(l)>5\cdot10^{-7}$ and $P(h)<-2\cdot10^{-6}$. Throughout $[l,h]$,
   $-0.788<Q<-0.786$. The kernel proof rounds lower bounds for
   each polynomial or its negative down to a mesh of $10^{-12}$
   at each multiplication. The experiment independently propagates
   both endpoints with a growing integer denominator.

Continuity and the sign variation give a unique crossing in $(0,1)$,
at $t\simeq1.672923$. There the fourth-trace difference is negative,
about $-0.000607$. `cyclic_separation` is the normalized finite-sum
statement. The passage from powers of the coherent Gram matrix to
these sums, the coordinate rescaling and noncongruence are written.
The example supplies no universal four-copy bound.

## What two entire traces recover on a line

**Written theorem.** For a compactly supported probability law on a
straight line the two functions $\operatorname{tr}\rho_t^2$ and
$\operatorname{tr}\rho_t^3$ determine the law up to translation and
reflection. Taylor data at zero through order $N$ suffice for $N$
equal entries, including repetitions. Order $2N-1$ suffices for
arbitrary weights on at most $N$ points. Any earlier normalization
has already discarded the original scale.

Choose centered real coordinates. Compact support makes both functions
entire in the parameter by their cyclic integral formulas. For independent
samples $X,Y,Z$ the Taylor coefficients times $(-1)^k k!$ are
$$
 A_k=\mathbb E(X-Y)^{2k},\qquad
 B_k=\mathbb E(X^2+Y^2+Z^2-XY-YZ-ZX)^k .
$$
Write $m_j=\mathbb E X^j$. At stage $k$, $m_{2k}$ has coefficients
$2,3$. Every other term uses known even moments and at most two odd
factors. Odd products of lower total degree are known by induction.
Until a nonzero odd moment appears the only possible new product is
$m_k^2$ for $k\ge3$ odd, as the smaller index in any unequal pair
is below $k$. On finding the first nonzero odd moment $m_r$, choose
its positive sign by reflection. Thereafter the only new product at
total degree $2k$ is $m_rm_s$ with $s=2k-r$. A smaller first index
vanishes and a larger one leaves the second index below $s$.

For $3\le r\le s$ odd let $u=1$ for equality and $2$ otherwise. The
two coefficients are
$$
 -u\binom{2k}{r},\qquad -3u[x^ry^s]\,(x^2+xy+y^2)^k .
$$
There are three choices of omitted sample. An odd exponent requires
an odd number $j$ of cross terms. In $(x+y)^{2k}$ the corresponding
choices have weight $2^j$, at least two and strictly more for $j=3$,
which is possible since $(r-3)/2,(s-3)/2$ are nonnegative integers.
Thus $B_k-3A_k/2$ has strictly positive coefficient on the unknown
product. This solves both equations, including the first square.
At $k=1,2$ only the new even moment is needed.

Order $K$ recovers all moments through $K$, since either all odd
moments through $K$ vanish or $2K-r\ge K$. Polynomial density on a
common compact interval gives the law. For equal entries use Newton
identities. For arbitrary finite weights interpolate on the union of
the two candidate supports. This proof concerns two one-variable
sample-variance laws. It makes no priority claim.

**A circle obstruction.** On one strict order-24 circle read the
following exponents modulo $24$ in units of a positive turn,
$$
 (1,3,6,7,8,9,10,11,12,14,16,17),\quad
 (0,2,3,4,5,7,8,9,10,11,13,18).
$$
These are [Simon's Example 3.15, P.1](https://publications.rwth-aachen.de/record/698365/files/698365.pdf#page=108)
after $j\mapsto j+6$ on the first list and $j\mapsto23-j$ on the
second to obtain his binary rows. The largest cyclic gaps are $8,6$.
Both choose one point per antipodal pair. If $f=1/2+g$ denotes either
indicator, $g(j+12)=-g(j)$. Odd terms in the translation average of
$f(j)f(j+a)f(j+b)$ cancel, leaving only pair counts and a constant.
The script verifies equality at all $576$ shifts $(a,b)$. These counts
determine all second and third traces, even with the oriented phase.
Centering preserves the cyclic phase and the RMS factors agree by the
pair data. The line hypothesis is substantive.

## Exact separation and continuity

The results in this section are independently checked **written**
arguments. A probe is a fixed nonadaptive real reading. For lower
bounds it can be any smooth symmetric function of the squared distance
list near the normalized domain. Stability means continuity to the
sorted list, equivalently weak convergence of the pair law at fixed
$N$. Total variation would be discontinuous even for one moving atom.

| Comparison, $N\ge4$ | Number of generic positive heat probes | Guarantee |
|---|---:|---|
| One specified seed and fixed hard system | 1 | Exact on its countable family |
| Same unknown seed on both sides | 3 | Exact |
| Independent unknown seeds | 5 | Exact, simultaneously for all hard word lists |
| One specified countable dense orbit | $2N-3$ | Continuous inverse at every attainable reading |
| All planar shapes on both sides | $4N-7$ | Uniformly continuous inverse, sufficient |

The one-probe bound assumes at least two histograms. Three and five
are sharp already for two order-five disks at a fixed radius strictly
above the necklace radius. The pointwise bound is sharp on a single
dense orbit, including at the closed fivefold necklace radius.
These comparisons allow skipped visits. The instruments need exact
real data. Equally spaced samples in the explicit theorem do not
require a generic choice.

**Why five suffice.** For each possible active mask every recorded
site is affine in its complex seed with algebraic coefficients. Omit
inactive letters before changing the radius. The countable collection
of all resulting lists covers interior and exterior hard rules and
contact choices. On the positive-RMS domain each normalized distance
is rational in two real variables. Two lists with independent seeds
give a four-dimensional comparison. Their reading difference
$F(u,t)$ is smooth in $u$, entire in $t$ and nonidentically zero
for distinct histograms, by removing the smallest exponential rate
successively. At a collision of five probes fix the five finite
multiplicities $k_j$. The equations
$\partial_t^{k_j-1}F(u,t_j)=0$ have invertible diagonal derivative
in the probe coordinates. Each stratum is locally contained in a
smooth graph over the seed variables. Countably many charts suffice.
Their projections into five-dimensional probe space are null by
local Lipschitz bounds. Take the countable union over lists and
multiplicities. The same argument with two or zero free parameters
gives the first two rows. This is a special case of the generic
separation method of [Sontag](https://arxiv.org/abs/math/0111135).

For computably enumerated comparisons one can construct separating
probes in any open box. Enumerate compact rational parameter boxes
certifying positive RMS and a positive lower bound on $|F(u,t_0)|$
at some rational $t_0>0$. At each stage choose a smaller closed
rational probe box with nonempty interior on which $\sum F(u,t_j)^2$
has certified positive minimum against that compact parameter box.
The bad projection is closed and null. Dovetail interval searches
and shrink diameters effectively. This constructs the instrument
without ensuring a continuous inverse.

**Where continuity fails.** The compact shape space consists of
centered positive semidefinite Gram matrices of trace $N$ and rank
at most two, modulo permutations. Its free rank-two part is a smooth
manifold of dimension $d=2N-4$. The omitted part has dimension
at most $d-2$. Rank one and reflections each cost at least $N-2$
dimensions, since after fixing a reflection axis at most $N$ real
coordinates remain before centering on the axis and fixing scale.
Coincidences cost two. A rotation of order $k\ge2$ leaves at most
$\lfloor N/k\rfloor$ representatives before fixing angle and scale.

On a dense open subset a histogram identifies a unique shape even
against degenerate competitors. Here is the argument behind this
use of [unlabelled distances](https://arxiv.org/abs/math/0304192).
Double centering linearly identifies squared edge coordinates with
symmetric forms on the centered subspace. If an edge permutation $P$
sends rank-two configurations to rank at most two on an open set,
the three-row minors of $P(xx^t+yy^t)$ vanish identically by
homogeneity and polynomial identity. At $P(xx^t)$ differentiate
along all $P(yy^t)$, which span. At rank two some three-row minor
has nonzero derivative by extending a nonsingular principal block.
Hence rank one is preserved. A binary distance vector supported on
a star must go to a binary rank-one vector with $N-1$ ones. It is
positive semidefinite since all edge values are nonnegative and
therefore describes a two-site split with $k(N-k)=N-1$, another
star. Stars determine vertices and their intersections determine
edges. Discard the finitely many proper algebraic exceptions.

Pad any at most $d$ readings to a smooth map into $\mathbb R^d$.
If its maximal rank is smaller than $d$, the constant rank theorem
gives different histograms on one fiber through each generic point
in an open set. Otherwise choose a regular value in the open image
avoiding the omitted locus. The finite fiber is even. Indeed choose
a regular radial direction from the value missing the omitted image,
by Sard's theorem and the dimension bound. The inverse image of the
closed ray is a compact one-manifold whose boundary is exactly the
fiber. Its two or more local inverse branches persist on overlapping
open images. Shrink to a generically determined first branch. In
either case there is an open set of shapes with a different
histogram sharing the same readings.

Every normalized shape can be scaled into an interior ball and
approximated by distinct sites of the dense orbit. Choose an actual
selection in that open set and approximate its rival by actual
selections. The readings converge to the first reading and the
histograms converge elsewhere. Conversely, compare one actual
selection with the entire compact space. Fix two labelled sites
at zero and one by similarity, leaving $d$ parameters. The graph
argument with $d+1$ probes works simultaneously against all countably
many actual references. Compactness forces convergence of the
histograms at each reference. This proves the sharp $2N-3$ count.
Comparing two arbitrary shapes instead gives $2d+1$ and compactness
on both sides gives uniform continuity.

### Realizing exact collisions

The lower bound for unrestricted seeds needs actual equalities.
Approximation alone would only prove instability. At a tuple $Z$
of distinct sites and four independent smooth similarity-invariant
outputs $G$, write $DG_Z(h)=\Re\sum v_j h_j$ for complex columns
$v_j$. The two relations $\sum v_j=\sum Z_j v_j=0$ imply that
deleting any two columns preserves their span $V$. Real rank gives
$V+\bar V=\mathbb C^4$. Choose two independent columns whose images span the quotient modulo
$\bar V$ (of dimension at most two), and two remaining conjugate columns
completing a basis. For arrays $a,b$ of fifth roots the determinant
of the columns
$$
 DG_Z(a),\quad DG_Z(ia),\quad DG_Z(b),\quad DG_Z(ib)
$$
is nonzero for some choice. After complex change of basis the four
chosen columns give a unique nonzero character coefficient
$a_j\bar a_k b_l\bar b_m$, as the selected indices differ.
For two outputs the same proof needs one array.

Use a local shape chart with distinct distances at maximal rank.
Retain independent readings and augment to four local coordinates
if necessary. Constant rank ensures that equality there implies
equality of the original readings. If $d>4$, choose a nearby
different shape $W$ in the same augmented fiber. The derivative in
complex $z,w$ of $G(Z+az)-G(W+bw)$ stays invertible. The implicit
function theorem therefore preserves a collision with different
histograms under all sufficiently small perturbations of the two
constant tuples. When $d=4$ and rank is smaller than four, move in
a fiber of the independent readings and use a nonsingular minor
of the augmented differential, holding the other parameters fixed.
At full rank use the two regular branches above. Choose a rank-two
array at the first tuple on a two-output projection, then at the
other tuple project modulo that first image and choose an array
giving the complementary two directions. For the shared-seed bound
use two outputs and $b=\zeta a$. At the diagonal the difference
derivative is the first derivative precomposed with $1-\zeta$.
Move to a nearby different shape in the same two-output fiber.

Scale both tuples into the interior. At the
[fivefold necklace radius](../../TDCSG/Supercritical/FiveEndpoint.lean)
the orbit from the left center is dense. Approximate each constant
site by a word from this center, remove inactive letters, and
prepend left turns fixing the center to prescribe its slope.
At the larger fixed radius all these affine maps hold on a common
seed ball of radius equal to the slack. The implicit solutions lie
there for sufficiently good approximations. Inverse paths between
visits give one physical walk for each list. This proves the lower
bounds four versus five and two versus three.

**Bounded histories.** For a finite menu of fixed affine lists, take
the compact closure of the monic coefficient vectors $c$ of the
polynomials with roots $D_{ij}$, $i<j$. This semialgebraic set has
dimension at most two. The closure of the graph of
$(c,d)\mapsto(c,d,(c-d)/\|c-d\|)$ for distinct vectors has dimension
at most four. Heat readings are analytic in coefficients via the
trace of the exponential of the companion matrix. Extend normalized
reading differences by the integral of the directional derivative
on the segment. At equal vectors the first $M$ nonconstant Taylor
terms detect every nonzero direction by the triangular Newton
Jacobian, including at multiple roots. Apply the multiplicity
argument on smooth strata. Compactness gives a positive lower bound
for the norm of the five normalized differences. Countably many
finite menus share generic probes. Their constants can differ.

Thus moments have a Lipschitz inverse on each menu. For coefficient
error $\delta$, surround the old roots by disks of radius
$(C\delta)^{1/M}$. On cluster boundaries the old polynomial has
modulus at least $C\delta$, exceeding the perturbation for $C$ large
by boundedness. Counts in each cluster persist along the coefficient
segment. Each cluster has diameter at most $2M(C\delta)^{1/M}$, giving
the sorted-list Hölder bound. At five sites no such uniform modulus
can hold over all horizons, by the dense-orbit result.

## What purity alone can certify

This is a **written result for unrestricted classical preparations**.
Every disk record gives a classical mixture. The optimization here
allows every probability mixture of coherent states. There is no
assertion that its optimizer is a finite disk trajectory.

Let $C_t$ be the least classical purity at mean photon number $t>0$
and $Q_t$ the least among all states at that mean. Set $T=3t$. For
standard normal density $\phi$, $h(v)=(-v)_+$ and $s=\phi*\eta$,
$$
 C_t>Q_t,\qquad
 \lim_{T\to\infty}T^{5/2}(C_t-Q_t)
 =\min_{\eta\ge0}\{4\|s-h\|_2^2+8\int v_+s(v)\,dv\}=J_*,
 \qquad 0.152<J_*<0.303 .
$$
Here $\eta$ ranges over locally finite positive measures on the real
line. The minimizer is unique, with isolated atoms strictly below
zero. Thus at high energy the loss due to the classical constraint
is concentrated near an upper edge in photon number.

**Finite energy.** Dephasing in the number basis removes squared
off-diagonal entries. For classical inputs it corresponds to
uniform phase averaging, leaving a mixed Poisson distribution
$r_n=\int e^{-x}x^n/n!\,d\nu(x)$ of mean $t$. A classical minimizer
exists. Initially allow mean at most $t$ and take a weak limit using
tightness and lower semicontinuity. The optimum is below one by a
nontrivial mixture. Scaling amplitudes outward strictly reduces the
Gaussian pair energy of any nonconstant preparation, so the mean
constraint binds.

The unrestricted minimizer has $q_n=b(u-n)_+$ with mass one and
mean $t$. The mean after normalization is continuous and strictly
increasing for $u>1$ by differentiating on each integer interval,
with $u=T+O(1)$ and $b=2/T^2+O(T^{-3})$ by summation. Direct
expansion for every diagonal competitor gives
$$
 \sum r_n^2-Q_t=\sum(r_n-q_n)^2+2b\sum(n-u)_+r_n .
$$
Every positive-mean mixed Poisson law has unbounded support, giving
strict inequality at the classical minimum.

A three-window witness uses $d=\lfloor\sqrt T\rfloor$ for large $T$
and $u-3d/4\le n\le u-d/4$. Cauchy–Schwarz gives
$$
 r_n^2\le\frac{(n-d)!(n+d)!}{n!^2}r_{n-d}r_{n+d}
 \le C r_{n-d}r_{n+d}.
$$
The ratio is bounded by $(1+d/(n-d+1))^d$. Sum
$r_{n-d}/10+10Cr_{n+d}-2r_n$ over the disjoint triples. It is
nonnegative classically. On $q$, $q_{n+d}=0$ and $q_{n-d}\le5q_n$,
so the sum is negative by order $1/T$. This is a separate measurement
of number bins. Even the entire purity curve need not determine the
photon probabilities. Every bin has positive probability for each
positive-mean classical mixture.

**The vacuum resolves Bloom at every intensity.** The calibrated
origin matters. Subtracting the centroids $44/6$ and $50/6$ in
step units and normalizing, the squared radii in units of $1/1364$
are respectively
$$
 (1936,1444,400,256,784,3364),\qquad
 (2500,1936,4,256,784,2704).
$$
After canceling shared entries the remaining triples
$(400,1444,3364)$ and $(4,2500,2704)$ agree in their first two
power sums. Write $f(x)=e^{-tx/1364}$. The signed mass at each
remaining entry has the sign of $(x-100)(x-2000)(x-3000)$. Subtract
the quadratic interpolating $f$ at those three knots. It contributes
zero to the difference. Since $f'''<0$ for $t>0$, the interpolation
remainder has sign opposite that of the mass at every entry. Thus
the vacuum probability $N^{-1}\sum_i e^{-t|Z_i|^2}$ is strictly
smaller on $A$ than on $B$.

The independent Lean proof `vacuum_lt` uses $z=e^{-t/1364}$ and $y=z^{12}$.
Six times the difference is
$$
 z^4(-1+y^{33}+y^{120}-y^{208}-y^{225}+y^{280}).
$$
After division by $(1-y)^3$ every coefficient of the polynomial
in parentheses is strictly negative, as verified by integer
cumulative sums and multiplication back. This measurement uses a
specified number basis. Unlike cyclic traces it changes under
displacement of the preparation relative to that basis.

**Scaling limit.** Push $\nu$ forward by $y=(x-T)/\sqrt T$ and
multiply by $T/2$ to obtain $\eta_T$. On each cell
$[(n-T)/\sqrt T,(n+1-T)/\sqrt T)$ put
$s_T=T^{3/2}r_n/2$, $h_T=T^{3/2}q_n/2$ and
$\ell_T=(n-u)_+/\sqrt T$, zero for $n<0$. The exact scaled excess is
$$
 4\|s_T-h_T\|_2^2+4bT^2\int\ell_Ts_T .
$$
On compact intervals $h_T\to h$ and $\ell_T\to v_+$ uniformly.
The kernel for $s_T$ is $\sqrt T$ times the Poisson mass at $n$
of intensity $T+y\sqrt T$. Stirling's formula bounds it below by a
positive constant when $v,y$ share a unit interval in
$[-\sqrt T/2,\sqrt T/2]$. Bounded excess and Cauchy–Schwarz thus
give $\eta_T([j,j+1])\le C(1+|j|)$ there. Extract a vaguely
convergent subsequence. For bounded $v$ the kernel converges locally
uniformly to $\phi(v-y)$, bounded by $Ce^{-c(v-y)^2}$ in this
central range by the quadratic Poisson rate bound. Outside it
monotonicity in intensity gives $O(e^{-cT})$ against total mass
$T/2$. Continuous cutoffs now give local uniform convergence of
$s_T$. Fatou's lemma proves the lower bound.

For the reverse inequality start from density $2(T-x)_+/T^2$ on
$x\ge0$. Its edge law is $h(y)\,dy$ truncated at $-\sqrt T$.
Here $r_n=2T^{-2}\mathbb E(T-Y)_+$ for a rate-one gamma variable
of shape $a=n+1$. The overshoot beyond $(T-a)_+$ is bounded by
$\min(\sqrt a,(3a^2+6a)/|T-a|^3)$ by the second and fourth central
moments, using the first bound at equality. Up to $n=2T$ this gives
a scaled discrepancy bounded by $C(1+|v|)^{-3}+O(T^{-1/2})$.
The latter term vanishes in squared norm and only the overshoot is
needed in the weighted upper tail away from $O(1)$ boundary indices.
Beyond $2T$ use $\Pr(Y\le T)\le e^T2^{-n-1}$. This proves convergence
of both cost terms for the trial. Its cost is $8/(3\sqrt\pi)$ by
integrating $8\int_0^\infty(g^2+vg)\,dv$ with
$g=\phi-v\Phi(-v)$ and $vg'=g-\phi$.

Any compact change of the edge law preserving positivity changes
mass and the mean of $x/T$ by $O(1/T)$. Restore both with two
smooth densities of distinct means supported strictly inside
$(0,1)$ in $x/T$, where the original density is bounded below.
The correction has photon entries $O(T^{-2})$, total variation
$O(T^{-1})$ and exponentially small weighted upper tail.
The compact perturbation converges by the same local limit, with
Gaussian tails in the central range and exponentially small tails
outside. The discrepancy therefore converges strongly in $L^2$.

To justify compact changes without assuming regularity, put
$\gamma=\eta-h\,dy$, $f=\phi*\gamma$. Finite cost gives the same
linear unit-mass bound by positivity of the Gaussian. Thus $f\in L^2$
and its first two derivatives grow at most linearly. For a smooth
cutoff $w_R(y)=w(y/R)$ equal to one on $[-R,R]$ and zero outside
$[-2R,2R]$, with $0\le w\le1$, Taylor expansion gives
$$
 \phi*(w_R\gamma)=w_R f+w'_R f'+O_{L^2}(R^{-1/2}).
$$
The remainder is $O((1+|v|)/R^2)$ on $|v|\le3R$ and has a Gaussian
tail beyond. Multiply $f$ by a second cutoff on $[-3R,3R]$ equal
to one on $[-2R,2R]$. Its second derivative norm is $O(R^{3/2})$
and its norm bounded, so integration by parts bounds the first
derivative norm by $O(R^{3/4})$. The term with $w'_R$ vanishes.
Dominated convergence handles the linear cost. This proves the
upper bound for all finite-cost competitors and gives existence
from the lower bound on an optimizing sequence.

Strict convexity in $s$ and injectivity of Gaussian convolution on
tempered measures imply uniqueness. Adding an atom and removing
compact portions of the optimizer give
$L(y)=(\phi*\phi*\eta)(y)+y\ge0$ with equality on the support.
The linear mass bound makes $L$ entire and it is positive at
nonnegative real arguments. Thus the support has only isolated
negative points. It must extend indefinitely to the left.

**Bounds on the constant.** Reflect $v$ to $x=-v$ and put
$S(x)=s(-x)$. With $a=5/4,k=1/5,c=6/125$ use
$q(y)=-ky(a-y)$ and $q(y+a)=cy^2(a-y)$ for $0<y<a$, zero
elsewhere. Then $\phi*((-x)_++q)\ge0$. Combine the three terms at
$y-a,y,y+a$ by arithmetic-geometric means using
$e^{a^2}<4c/k^2$. Completing the square gives
$J_*\ge4\int(-2qx_+-q^2)=3281/21504$.
For the upper bound take the reflected measure
$x\mathbf{1}_{x>A}\,dx+m\delta_b$ with $A=11/4$, $b=41/20$, $m=13/4$.
Write $K(d)=e^{-d^2/4}/(2\sqrt\pi)$, $d=A-b$. Integrating the
first variation as the interval $(0,A)$ is removed, then adding
the atom, gives
$$
 \frac8{3\sqrt\pi}-\frac{4A^2}{\sqrt\pi}+\frac{4A^3}3+
 8m(2K(d)-b\Phi(d/\sqrt2))+4m^2K(0).
$$
Using $3.14159265<\pi<3.14159266$ and alternating Gaussian and
integrated Gaussian series gives $0.30259$ to $0.30261$. The exact
minimum and a matching upper bound for the number of optimal radial
shells remain open.

## What other records retain

The same pair histogram can be perfectly informative for a designed
statistic and silent about the physical experiment that produced it.

* **Quasicrystals and direction.** The [fivefold observer](walls-chord-observer.md)
  sees the two lengths and their opposite golden weights. The
  [Penrose reconstruction](walls-observer-penrose.md) requires four
  consecutive observations, scale changes and five simultaneous
  directed neighbor tests at a common site. A length histogram has
  forgotten all three. Try adding anchored triangle counts to
  successive cuts and test which window ties remain invisible.
* **Boundary and smooth motion.** The [fast-center fit](smoothing-edge-recovery.md)
  retains a physical horizon and angular bins at a moving edge. The
  [rate crossover](smoothing-twist-crossover.md) uses signed squared
  radii and a flux across a level. Rotating the whole cloud leaves
  every heat sample unchanged, even though the fitted direction
  rotates. Compare the angular signal with noise after retaining
  one reference direction. The affine-mask proof does not cover
  nonlinear smooth twists.
* **Tensors and detectors.** The cyclic contraction identifies the
  end of one edge with the start of another. In contrast, taking
  powers of a scalar pair average gives independent edges. The
  [thermal tensor](holonomy-thermal-tensor.md) measures polynomial
  degree with specified logistic inputs. Converting a variable
  reading to odds uses division. Its degree cost cannot be inferred
  from the heat sample count. Test the cyclic contraction with a
  missing index wire and an independently calibrated reference.
* **Spin, clocks and continuation.** Reversing the fivefold circle
  preserves every heat sample. Returning after five positive exterior
  steps changes the half-angle sheet. Ten return to the lift. The
  [marked spin experiment](walls-spin-odds.md) uses four specified
  branches at original odds, and averaging spin sheets changes
  the argument to squared odds with a sign. The
  [loop criterion](holonomy-thermal-cover.md) uses the Fourier
  support of the chosen period. Physical [chord words](../../TDCSG/Suspension/ClockWords.lean)
  have lengths $5,6$ at five and $4,6$ at ten. Inserting a full
  active turn cycle between selected visits leaves the samples
  untouched and changes elapsed letter time. Test one clock mark
  and one lifted endpoint in addition to the scalar germ.
* **Quantum and regional recovery.** A scalar trace gives no
  arbitrary-superposition decoder. At conductor $25$ the
  [three-label detector](physics-primitive-readout.md) keeps five
  logical dimensions with full output and four with primitive
  output. Its missing directions are part of the problem. A
  finite histogram gives a rational chord germ, whereas the
  [signed-square capacity series](../../TDCSG/Physics/SquareBoundary.lean)
  has a natural boundary at $|z|=1/\sqrt{20}$ after subtracting
  $1/(61440(1-6z))$. There one takes the minimum over sector
  ranks separately at every length. Fixed sector counts have
  rational generating functions. The minimum retains an irrational
  angular oscillation on the $(\sqrt{20})^k$ scale. The corresponding
  [inverse-dimension series](../../TDCSG/Physics/SquareBoundaryDirichlet.lean)
  encounters a natural line at $\Re s=\log(\sqrt{20}/6)/\log6$.
  A positive-temperature average of scaled ranks is a different
  observable. Merely specifying the exponential rate of a varying
  temperature cannot guarantee a natural boundary. Test separately
  which sector choices can be read coherently at each length.
* **Algebraicity.** The repeatable segment used equal slopes and
  nearby endpoints. No restriction was obtained on all its
  intermediate cyclotomic coordinates. The
  [varying tube criterion](critical-planar-rank.md) would give
  degree at most twelve at seven if arbitrarily long near-threshold
  switch paths fit a uniformly bounded number of bounded-width
  tubes. A first test is to track the full integer excursion along
  the close-return segment alongside its small projection.

## Reproduction and scope

From the project root run

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Physics.HeatRecord
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/HeatRecords.lean --check
```

Omit `--check` to regenerate the SVG. The script uses independent
integer counts for the rulers, three cumulative sums, interval Horner
and the order-24 shifts. The physical coordinates, Gaussian readings,
Chebyshev evaluations and plotted points use floating point.

Start at $0.35+0.8i$ at radius $2.7$ and record all five prefixes,
including the seed. Here $A$ is the clockwise left letter and $B$
the clockwise right letter. The heat and coefficient readings are

| Word | $E_{1/4}$ | $E_{1/2}$ | $E_1$ | $a(1)$ | $a(2)$ |
|---|---:|---:|---:|---:|---:|
| $AAAA$ | 0.645045 | 0.465959 | 0.311168 | 1 | −1 |
| $ABAA$ | 0.662448 | 0.502016 | 0.361855 | 3.935080 | −13.466247 |

The script checks odds calibration at all nine widths $j/4$ and
the pentagon multiplication table through both factors $40$.
Plate 17 continues the first word with $3200$ deterministic letter
choices by $s\mapsto48271s\bmod2147483647$ starting at $13017$,
choosing left below $1073741824$ after updating. Only active steps
add colored points. The right panel uses the separate radius-$22$
block construction. A plotted trajectory or a generic five-tuple
does not certify a uniform noise margin.

The checked Lean statements concern the finite inverse, arithmetic
transfer, Gram and odds identities, physical progressions, cyclic
polynomials and the vacuum inequality. The line-law inverse, sample-count geometry, continuous
purity optimum and comparisons between instruments are written
arguments. The endpoint question, the sharp numerical edge constant,
and stability of higher cyclic inversions at vanishing odd moments
remain unresolved.
