# Independent review of finite preparations and local Penrose selection

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [preparation bounds](physics-purity-list.md) count entries in
a planar law of prescribed mean photon number. The
[local selection problem](walls-golden-local.md) counts distinct
endpoints and uses only displacements from each site. A repeated
visit can change the weight of a coherent state while leaving the
entire endpoint photograph unchanged. Neither result assigns a cost
in disk letters to a prescribed classical mixture.

## How many entries can achieve the purity gap?

I obtain the same four orders at gap $O(T^{-5/2})$ above the
unrestricted quantum minimum, for $T=3t$ and $R=\sqrt T$. The
constant implicit in the gap can depend on the construction.
No choice of a leading edge constant is required here.

* **Reference.** On writing $u=n+\theta$ with $0<\theta\le1$,
  the derivative of $T$ with respect to $\theta$ is
  $n(n+2)/(n+2\theta)^2$. The adjacent formulas agree at the
  integers. The normalizing denominator for the diagonal optimizer
  is $(n+1)(2u-n)=T^2+3T+O(1)$, so its two leading terms in
  purity are $4/(3T)-2/T^2$. The trial gives exactly those terms
  from integrating the untruncated potential. The discarded
  part costs $O(R^{-3})$ times a Gaussian in the inward distance,
  integrated against $O(d/R^2)\,dd$. The midpoint comparison
  consequently applies even to lists outside the disk.
* **Adjustable weights.** With the stated Fourier convention the
  squared discrepancy inside the cutoff disk is
  $O(T^{-5/2}e^{K^2/4})=O(1/(T\log T))$. The positive diagonal
  of the disk autocorrelation costs $\pi K^2\sum w_i^2/4$.
  Against $16\pi/(3T)$ this gives $3TK^2/64$ to leading order,
  hence $9/32$ in units of $T\log T$. Merging repeated sites
  strengthens this test. For the converse one may take
  $m=\lceil30R\sqrt{\log T}\rceil$. The factorial bound gives
  a Taylor error at most $(e/6)^{m+1}$ up to frequency
  $5\sqrt{\log T}$, and the remaining Gaussian mass divided
  by $4\pi$ is $T^{-25/4}$. The positive cubature includes the
  quadratic moment and needs only $O(T\log T)$ sites.
* **Uniform weights.** On the inward strip the smoothed trial
  contributes order $D^2/R^2$ against discrepancy
  $O(M_1\sqrt D/R^2)$. Choose $D$ before taking $R$ large.
  The factor $2e^{-D^2/4}$ controls the remote contribution
  through the broader Gaussian, whose integral on this same
  strip has order at most $D^2/R^2$. A tail bound times the
  total mass alone would lose the power of $R$. On a unit disk
  the squared kernel integrates to $(1-e^{-4})/\pi$. The collar
  captures this contribution for each diagonal even when the
  unit disks overlap. Thus
  $\mu(B)/N=O_D(R^{-5})$ and $N=\Omega(R^3)$.
* **Rounding and coverage.** For $L=\lceil R^3\rceil$ the first
  radius satisfies $a_0^2\sim j/(2R)$. On the inner half the
  floor argument is bounded below by a constant times
  $\epsilon\sqrt j$. On the outer half it grows at least
  linearly in $R$. Making it at least three gives centered
  polygons and ensures rounding retains at least two thirds
  of the trial mass in each ordinary band. The endpoint is
  unique by strict increase of the radial distribution. The last
  band has width in $[D-\epsilon,D)$ and receives all remaining
  entries regardless of their residue modulo three. The cubic
  signs at the two outer brackets have margin at least $243/2560$
  and at the inner brackets at least $1/20$. The shift of
  normalized mean can be made less than $1/8$, keeping every
  root strictly inside the physical band.
* **Energy error.** The fourth angular derivative costs $O(r+r^4)$
  times a broader Gaussian. Near zero the summed bound is
  $O(R^{-4}\int_{a_0}^2 r^{-2}\,dr)=O(R^{-7/2})$ with Gaussian
  decay. Elsewhere the squared norm costs at most
  $O(R^{-5}\int_0^R(1+d)^{-2}\,dd)$. The outer polygon has
  order $R$ sites separated by a fixed positive chord length.
  The resulting $O(R^{-3})$ local mass bound and $O(R^{-2})$
  total mass give the same squared error. Finally the quadratic
  part of the potential integrates to zero against the difference,
  and bounded displacement on each annulus preserves Gaussian
  decay with a smaller exponent. This supplies the separate
  $O(R^{-5})$ cross term.

These rates have written proofs. The [finite Lean identities](../../TDCSG/Physics/PurityList.lean)
include the convolution constant $\pi/4$ for the unnormalized
squared Gaussians and the weighted trace formula. The
[three-node rule](../../TDCSG/Physics/PurityListMoments.lean)
allows both endpoints in each moment bound.

## Independent numerical checks

I enclosed every square root of a nonnegative rational $v$ between
$2^{-80}\lfloor\sqrt{\lfloor 2^{160}v\rfloor}\rfloor$ and that
number plus $2^{-80}$. With $n$ entries already placed, enclose
$a=R\sqrt{1-\sqrt{1-n/L}}$ and then
$b=a+(2/5)/\sqrt{1+R-a}$. Evaluate $(L F(b)-n)/3$ at both
endpoints using monotonicity of $F$. The floors agreed and matched
all 203 counts printed by instrumenting the
[script](../../scripts/physics/PurityList.lean). The stop tests were
unambiguous. The fourth column gives a lower bound on the distance
from any floor argument to the nearest integer.

| $R$ | Ordinary bands | Outer entries | Margin | Direct scaled gap | Weighted sites | Weighted scaled gap |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 32 | 765 | 0.011271 | 3.17350718836 | 2,548 | 1.094820687 |
| 12 | 66 | 1,127 | 0.015061 | 2.37601805007 | 6,762 | 1.228197345 |
| 16 | 105 | 1,543 | 0.002780 | 2.39838532835 | 13,166 | 1.296524810 |

I integrated the polynomial density in midpoint coordinates, used
the trigonometric roots of the cubic, and summed all Cartesian
pairs, including the diagonal, without an angular cutoff. I also
obtained $610.047758$ for the sparse 512-entry list. For adjustable
weights I computed Legendre roots by Newton iteration and integrated
every angular difference. Doubling both quadrature orders changed
the scaled gaps by less than $1.1\cdot10^{-11}$. For comparison the cap at
mode 256 can affect the scaled result by at most
$4\cdot16^5\exp(512(\cosh(1/4)-1)-64)/(1-e^{-1/4})<3\cdot10^{-14}$,
summing both tails for each of the two polygon averages. These
energies are floating-point checks. Only the floor and stopping
decisions above used rational enclosures.

## What the oriented patch sees

The [collision theorem](../../TDCSG/Walls/GoldenLocal.lean)
retains the center, all displacements in the ball, and their
absolute orientation. It allows all decisions on the source rim.
With the translation and multiplier in the specified affine
classes, changing the center label from weight two to weight zero
changes neither the coarse class nor the list of candidate relative
offsets. The offsets have bounded projections in both planes.
Refining an open cell for their finitely many translated window
tests deals also with a compact source window that has a thick
boundary. A point of the weight-zero layer cannot return to the
selected set under a different label, since the weight is invariant
modulo five. Nonzero multiplier is essential here. The
[script](../../scripts/walls/GoldenLocal.lean) constructs an actual
embedded example inside the radius-twenty disk window.

The [radius theorem](../../TDCSG/Walls/GoldenLocalRadius.lean)
has two distinct converses. The binary residues seen from one
center reveal the coarse class in bounded radius. Indeed no
nonzero translation of an elementary two-group preserves a set of
five elements. For complete site identification a net of internal
offsets probes just inside a supporting line in the direction of
the internal difference. Even patch inclusion forces the latter
difference below $1/(2L)$. For two distinct points in a crop of
radius $L$ this contradicts the algebraic norm lower bound since
the physical distance is at most $2L$. This uses full patches
extending beyond the crop. The lookup that follows can depend on
the crop and on the desired labels.

For the sublinear bound I counted distinct supporting lines.
A displacement of size at most $s$ whose translated
test matters lies in a bounded internal box. In any one of the
decagon directions the projected offsets, up to a fixed common
factor, lie in a quadratic integer lattice, with conjugate size
$O(1+s)$. There are $O(1+s)$ lines including those of the four
target polygons. In a cell of physical diameter $O(a)$ and
internal diameter $O(1/a)$, only the physical crop collar and
the internal strips around those lines can upset the count.
For each fine class the resulting normalized error is
$O(a/L+(1+s)/a)$. The unit adjustment
$a\asymp\sqrt{L(1+s)}$ works uniformly over all patch decisions,
including a different rule at every $L$. Thus even a rule given
the coarse class cannot select the hidden tiling at vanishing
error for $s=o(L)$. The precision conclusion requires a positive
lower bound on the output density.

At index one write $S$ for the area of a unit pentagon and $I$
for its intersection area with its negative. In a common internal
coordinate the overlap is a regular decagon of apothem $\varphi/2$,
so $I=10(\varphi/2)^2\tan(\pi/10)$. Both large pentagons contain
both small ones. The gain over rejecting every site is one per
unit area covered by exactly one small pentagon and three on
their intersection, in units of one fine class. This subtracts
$2S+I$ from $2(1+\varphi^2)S$. At matched scale divide the result
by $25|H|$ for $|H|=5\varphi^2\sin(\pi/5)$. The error fraction is
$3/(25\sqrt5)$, while the selected fraction is $1/(5\sqrt5)$.
At larger index the pointwise probability is at most
$4/(5J)<1/2$ and rejecting all sites minimizes the limiting error.

The sharper estimate with $p=1+s$ also checks out. The dual
lattice's nonzero product bound follows by balancing the two
components with reciprocal golden scalings. For each smoothed
internal difference the physical and internal frequency radii
have product below this bound. Periodization therefore has just
its constant term. At smoothing scale $\delta$, the physical
boundary envelope integrates to $O(L/\delta)$ and the internal
one to $O(p\delta)$. Both envelopes vary by at most a constant
factor on a common scaled fundamental cell. The coarsest term
uses $p\delta=1$ and the finest unsmoothed remainder uses
$\delta\asymp1/L$. Summing costs $O(Lp(1+\log(L/p)))$ in raw
counts. The argument handles arbitrary ties because the
envelopes cover the supporting lines themselves.

## Transfer to actual photographs

The essential extra input is a **bounded additive** depth error.
Convergence of the depth body without a rate would leave too much
uncertainty for a growing number of translated tests.

1. The signed suffix coordinates need two bounded real corrections
   to cancel the physical endpoint on a fixed central patch. The
   internal cost changes by a bounded amount, giving the lower
   bound by the kernel polytope.
2. For the [strict vertex walk](walls-depth-decagon.md#a-vertex-with-strict-tests)
   with $n$ blocks the total repetition count is
   $k=\varphi n+O(1)$. Its star velocity is
   $(\varphi^2+1)D^\star/(2\varphi+1)$, which equals the
   specified vertex. Bounded gaps of returns to a fixed
   neighbourhood in an irrational circle rotation give bounded
   errors in length and star coordinate for **every** budget.
   The start near $-1.44-1.77i$ lies inside the left disk,
   and $3.11+0.005<25/8$. The fixed strict spells to and from
   that neighbourhood allow a common perturbation of the start
   after shrinking the return interval.
3. The two adjacent velocities approximate the target rotated
   back by the intended slope in internal coordinates. At the
   resulting small translation $y$, the correction endpoint
   $x-\zeta^i y$ still lies in $A_i$, with bounded star norm.
   Using the [depth theorem](walls-depth-window.md#checked-bounds)
   at the smaller radius leaves the slack needed to change
   the start to $y$.

At zoom $T$ this gives strips of width $O(1/T)$, including the
floor in $N$. For a disk and all its observations lying inside
$|x|\le\rho T$ with fixed $\rho<r-\sqrt{3+\varphi}$, the same line
count bounds the affected fraction by $O((1+s)/L)$. The comparison
labels the actual photographed sites by a fixed limiting target.
For linear-radius separation the extra requirement that $L/T$ be
sufficiently small keeps the support error below the norm gap.

I enumerated the strict model independently in the basis
$q=u+\zeta^2v$ with $q=x/(1-\zeta)$ and $u,v\in\mathbb Z[\varphi]$.
For crop radius $L$ in these coordinates the real coefficients
have magnitudes at most $L/\sin(\pi/5)$, their conjugates at
most $2\varphi/\sin(2\pi/5)$. I used exact quadratic inequalities
for squared distances and supporting lines, storing each oriented
patch as an unordered set of offsets. At $L=8,16,32,64$ I found
643, 2,691, 10,919 and 43,973 sites with 63, 251, 987 and 3,951
selected. The small-pentagon decisions missed or wrongly included
33, 151, 591 and 2,363 sites. At $L=8$ the optimal lookup on the
target class made 63, 23 and zero errors at radii zero, one and two.

For the actual walk I used breadth-first enumeration in the original
physical coordinates, applying $x\mapsto c+\zeta^{\pm1}(x-c)$
exactly when $64|x-c|^2\le625$. At depths 67, 68 and 69 I obtained
32,653, 33,591 and 34,515 distinct sites. Multiplying by $\varphi^6$
and cropping at physical radius $8|1-\zeta|$ left 639, 683 and 683
sites. The first crop lacked four model sites. The others each
contained all 643 plus forty extras.

## Marks and registration

Four active residues have four different open decision regions,
and the inactive group provides a fifth. This forces five values
for a residue marking queried only at the center. A binary mark
at every site of one fine residue suffices to recover the relative
class from the bounded distance to a marked site. Both statements
concern approximation to arbitrarily small limiting error.

For exact selection I checked the [exterior calibration](walls-golden-local.md#a-single-exterior-phase-as-a-binary-sensor)
against the [right layer](walls-coset.md) and the
[left tie rule](walls-offset-shift.md). Moving the observer from
$-1$ to $9$ changes the right numerator by $-5$, leaving its
nonzero residue and strict interior filling intact. The observed
pair of marked residues has difference of order five, so cannot
be exchanged by translation. This recovers the center residue,
including rejection outside the prescribed affine copy of $O$.

For the centered one-sided target, multiplication by $-\varphi$
scales the internal coordinate by the **positive** factor $\tau$.
The tie direction is preserved. The scaled exterior decagon lies
strictly inside the target hull, so the source admits each needed
left marker. The doubled real part of $-\zeta-\zeta^2$ is one
and $\sqrt5=2\varphi-1$ vanishes modulo $1-\zeta$. This supplies
the required supporting line without changing the marker residue.
Tangential shifts stay in the same ideal and are dense on the
line. At a vertex one needs both incident tests. The finite
subcover argument selects a common finite set of offsets.
This uses one registered exterior phase and its coincidence bit
at every source site. It gives no reconstruction from one circle,
or from an unmarked time series of the interior orbit. With fixed
placement, countably many registrations and phases give only
countably many supporting lines. For a generic internal shift
a small pentagon edge avoids coincidence with every such line,
so any fixed radius leaves an open region of error on that layer.
The small pentagon lies strictly inside the hull, as needed for
positive density on both sides of the edge.

## Reproduction

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(find TDCSG -name '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean scripts/physics/PurityList.lean
caffeinate -i lake env lean --run scripts/walls/GoldenLocal.lean
~~~

The [umbrella](../../TDCSG.lean) and all 23 example modules built
in 11,264 jobs. The 20 unused-tactic warnings came from
CriticalRadius/Eight and CriticalRadius/Twelve. All 4,654 self-tests
passed. The 16 animations gave no engine errors and no labels closer
than three pixels. Both scripts passed.
Fresh clients checked types and printed axioms for every public
root through the umbrella and the relevant topic,
[Physics](../../TDCSG/Physics.lean) or [Walls](../../TDCSG/Walls.lean).
I tested a corner of the cubic moment rectangle, two unequal
weights at a coincident site, the diagonal bound for eight entries,
radius-seven crop separation under arbitrary rim choices and
the impossibility of including a class-zero open-window patch in
a class-four closed-window patch at the class recognition radius.

Use the [empty-environment recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with [all declaration kinds](referee-report-walls-star.md#reproducing-the-replay)
and the selector

~~~lean
  let selected (m : Name) := ["TDCSG.Physics.PurityList", "TDCSG.Walls.GoldenLocal"].any
    (m.toString.startsWith ·)
~~~

I found 17 public roots in the two PurityList modules and ten
in the two GoldenLocal modules. All 21 theorems, including five
generated equations, and six definitions matched their exported
kinds. Lean 4.36.0's default kernel accepted the 319,372,214-byte
format 3.1.0 export from an empty environment. The closure contained
36,863 distinct theorems, 9,605 definitions, 947 inductive types,
1,035 constructors, 949 recursors and two opaque declarations.
The only axioms in the export or printed by the clients were
`propext`, `Classical.choice` and `Quot.sound`.

I parsed all eleven project role files and checked the local links
and heading anchors in the two guides, both proofs, this report
and the role directory. The portable goal was unchanged.
The reviewed Lean sources had no proof placeholders, native
decision shortcuts or new axioms. I did not audit external links
or formalize the asymptotic and marked-selection arguments.

A next joint test is to prescribe actual endpoint multiplicities
for an equal preparation inside a central patch, then compare its
purity with that of the same sites counted once each. The bounded
depth error controls access to each site. A bound for the length
of one walk visiting all of them would require an additional
argument about transitions between the sites.
