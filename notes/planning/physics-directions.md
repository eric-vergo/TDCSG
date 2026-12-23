# Questions after the disk experiments

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

These are proposed tests following [the paper](../physics.md) and the
[mathematics review](../mathematics-review.md). Numbers follow the
[research guide](research-agents.md#choose-a-role). Directions 1–4 and
7–11 are active. Specialists 5 and 6 advise on specific questions and
can review independently. They have no automatic turns.

A useful first comparison joins [tiling codes](#11-which-erasures-can-a-tiling-code-survive)
to [quantum recovery](#4-how-does-the-memory-fail). A memory might
survive the loss of a large connected region yet leak information at
a handful of widely separated sites. Test both with the same encoder.

## Step 0. What counts as the same tile?

Before the nine specialist turns, have `tdcsg_generalist` agents build
this shared foundation once. A separate generalist checks it through
public imports. Repeat the checks when the representation changes.
This work uses no specialist turn.

Start with Mathlib's [individual tiles](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/Tiling/Tile.html).
Use the pinned `DiscreteTiling.Prototile`, `Protoset` and `PlacedTile`.
A prototile specifies a region and the motions that leave its markings
unchanged. A placed tile retains its type and a placement modulo those
motions. Use an indexed family `ι → PlacedTile ps`. An address, a type
and a region in the plane can carry different information. Reindexing
addresses must also carry the erasure mask and adjacency along.
Keep any adapter for the [proposed collection API](https://github.com/leanprover-community/mathlib4/pull/33928)
separate. Check the installed declarations before changing imports.

1. **Geometry.** Realize the [fivefold rhombs](../../TDCSG/Walls/PentagridTiling.lean)
   as translates of a finite palette. Recover their closed regions and
   vertices. Transfer coverage, disjoint interiors, permitted shared faces
   and local finiteness from the existing tiling proofs. State matching
   rules and global extendibility separately. A finite crop need not
   cover the plane.
2. **Markings.** Fix the type and placed region. If $K$ preserves the
   region of the prototype and $H$ preserves its markings, identify the
   remaining choices with the cosets $K/H$ after choosing a placement.
   Test a proper nonnormal subgroup and two types with identical regions.
   Record which choices the observer sees. A marking count alone gives
   no quantum distance.
3. **Motion.** Compare rigid placement with the pointwise action of
   a disk word. Certify the motion on each region where the successive
   disk tests agree. Test a tile cut by a rim before treating a word as a
   permutation of whole tiles. Specify the rule for points on that rim.
4. **Readout.** Fix the addresses, observation and erased subset. Split
   the observed rows into lost and retained registers of the
   [patch decoder](../../TDCSG/Physics/CodePatch.lean). Check recovery of
   cross terms and compare with the same experiment after forgetting
   marks. Distinguish information supplied by the encoder from information
   forced by disk motion.

**Shared results.** Use the [tile library](../../TDCSG/Tiling.lean) and
[worked examples](../proofs/tiling-foundation.md) to test a proposed
extension. The [proof checks](../../scripts/reviews/TilingReview.lean) and
[enumeration](../../scripts/plates/TilingPlate.lean) exercise the public interface.

**Handoff.** Require a fresh downstream example, an adverse case,
an axiom audit and kernel replay. Send the geometry and motion hypotheses
to 1, the readout and decoder to 4 and the common family of observations
to 11. Apply the [distance bound](#11-which-erasures-can-a-tiling-code-survive)
only after identifying every physical degree of freedom.

## 1. Which patches does the dynamics select?

Above the first fivefold threshold, [every finite cyclotomic pattern](../proofs/physics-cloud.md)
occurs after sufficient contraction. For [Hearn's observation](https://youtu.be/uHyO7eVun08)
fix the seed, scale, origin, signed word budget and selection rule before
viewing the overlay. At criticality record weight-zero labels, internal
radius, edge multiplicities and least strict cost on a specified word ball.
Test whether the rule selects between overlapping A and B while rejecting
the unmatched fan X.

For an infinite orbit strictly above onset, any open ball about
zero still has [unbounded affine capacity](../proofs/censored-sweep.md)
after removing a set whose closure has empty interior. Yet one
infinite line section in that crop realizes both golden and integer
displacements from one anchor and cannot carry even a qubit.
How many points off the line suffice at a fixed dimension?

Require a surviving path to every site, checking the starting
point and every intermediate position. Above the fivefold
threshold $R$, [a finite family of words](../proofs/prefix-safe.md)
still works at every width. Pick the words before the orbit or
the forbidden set, then choose a common starting point in the
orbit. The words allow a positive margin for activation. In a
central crop of radius $0<\rho\le r-R$ the sharp feasibility test
at dimension $k\ge2$ and positive clearance $\epsilon$ is still
$\epsilon<\rho\sin(\pi/(4k))$.

Can the starting point be fixed before choosing the width?
[A single wall](../proofs/thin-wall.md) can leave every component
of a prescribed orbit finite, even while sparing any prescribed
finite set. The construction handles countably many seeds and
all radii at once. Yet any fixed nowhere dense wall leaves
a dense set of other seeds whose orbits avoid it completely.
The [projection test](../proofs/line-safe.md) gives a positive
answer for every closed forbidden set with zero length, measured
by one-dimensional Hausdorff measure. In fact it suffices that
the projections onto five prescribed axes all have empty interior.
The orbit has a surviving anchor arbitrarily near zero whose
component closure contains the common accumulation set of the
infinite orbits. That anchor works for all crops, dimensions
and admissible clearances in the central disk. Closedness matters.
Intersect the negative example with the countable set of reachable
sites and the wall still breaks the orbit, now with zero length.

For any common order at least three, [a whole surviving component](../proofs/wall-capacity.md)
supports unbounded one-erasure dimension exactly when it is
infinite. Given only $u$ points off a line, there are at most
$5u+5$ points in the entire component. A last active step onto
the line comes from one of those $u$ points or from the single
possible intersection for that letter. This argument requires
all intermediate sites. Finite additional deletion still leaves
some component with unbounded capacity if one existed before.

At five take the infimum of the lengths of **closed** walls that
leave only finite components of a prescribed infinite orbit. This
cost grows as $r^2$ for large $r$. Attainment is open. The [lower bound](../proofs/wall-lower.md)
counts shifted copies of a single critical chord. Its prefix
motions encounter enough wall in each of many regions. For each
fixed prefix those regions are disjoint. Overlap between different
prefixes costs a factor equal to the number of prefixes.
For the [upper bound](../proofs/wall-price.md) keep a finite set of
first exits for each of countably many anchors. Their limit
points lie on regularly spaced parallel lines in finitely many
directions. The resulting wall has length at most $1800(r+1)^2$
inside the ball of radius $r+1$ and works for any prescribed
countable family of seeds. What happens to the cost as $r$
decreases to $R$? Above onset, no closed wall of finite length
bounds component sizes uniformly on an infinite orbit. Allow
positive area and ask how the best uniform size bound depends
on the probability of deleting each site under a random thickening.

At $5/2$ even [adaptive finite disk queries](../proofs/walls-edge-transcripts.md)
accept unused pairs whenever they accept a sufficiently contracted
side of the tested rhomb. Keep the shared displacement and transport
word fixed. [Swapping the centers](../proofs/swap-transcript.md)
distinguishes any two midpoint arrivals within budget $L$ by depth
$28L^2+5L$. A [single returning experiment](../proofs/joint-probe.md)
of length at most $2(m-1)\min(CL,28L^2+5L)$ identifies the start
among $m>0$ distinct candidates. The linear bound uses an existential
constant $C$. Find a rule selecting which identified pairs are edges,
and check it on
[held-out patches](../review/windows.md#verification-and-next-tests).
For a related question about one forward itinerary see
[Mendes on coding discontinuous maps](https://doi.org/10.3934/dcds.2010.27.369).
Here a query can start a new signed word at either endpoint.

For a [priced comparison](../proofs/priced-edge.md), a route of length
$L$ from zero and a probe of depth $N$ cannot see perturbations of
size less than $1/[550(L+N+1)^2]$ at $5/2$. The translated competitors
eventually exceed any fixed arrival budget. In a [matched test](../proofs/joint-probe.md)
the true pair and the unused pair fit a common arrival budget
$C'(N+1)^2$ at both endpoints and agree on all probes of depth $N$.
The displacement and active transport coincide. Close the gap
between square-root and linear depth in the arrival budget.

For eight and twelve directions use the [finite-window bounds](../proofs/physics-lattice.md)
to identify the orbit lifts and translation ideals. At seven a single
complex conjugate misses part of the internal space. Supply 11 with the
legal sites, paths, scale and [exterior controls](../review/windows.md#exterior-rotations-and-selecting-vertices).

## 2. Can visibility be quantified?

In [one fivefold chart](../proofs/adaptive-rows.md), 392 seed packets
can be identified on nine reads from 196 sites. Both counts are optimal.
Every [ordered table](../proofs/switch-table.md) separating $2m$ packets
with $m$ sites switches each bit twice around the cycle. Losing a site
merges both pairs of adjacent rows where it switches. The order
$012102$ also merges two nonadjacent rows after a single loss.
The [common table needs linear internal radius](../proofs/linear-crop.md)
in the number of sites, even when only the seed centers must give
the specified answers. The sufficient upper bound allows physical
offsets of order the reciprocal site count. Find the smallest crop
if we may change the table but keep both optimal counts. Test unknown
registration together with bit errors. The sites can depend on the
disclosed erasure.

[Stable line cuts](../proofs/switch-synthesis.md) give exactly the
same sets of $2m$ distinct readings once the sensor order can vary.
A [prefix with one free bit](../proofs/star-table.md) tests the limits
of this equivalence. It occurs at arbitrary width in both experiments.
A fixed list of taps on a mechanical sequence can supply its entire
table only through width three. More generally, for a full installed
table the [exact test](../proofs/arc-test.md) is to choose fixed column
polarities and assign every row positive weight so the column means
agree. The phases may vary by row. A twelve-row table passes every
two-column reversal test yet fails this criterion under every mask.
At a [prescribed reduced slope](../proofs/arc-grid.md) $p/q$ between
zero and one, the weights must be positive integers of sum $q$,
with each masked column totalling $p$. This suffices on an
installed table. With independent phases the least span of the
taps is $q$ minus the largest cyclic gap attainable among
realizing tap residues. Even for the same two sensors, the four
binary rows at slope $2/(2n+1)$ require span $n$ for every
$n\ge2$. Test an ordered phase constraint with a fixed seam.

For [the two smallest possible denominators](../proofs/tap-domino.md),
every realizable table of $2m$ different rows has least span $2m-2$.
The $m$ pairs of consecutive integers formed by the tap times and
their successors must be disjoint modulo $q$. At $q=2m+1$ put
$a=\min(p,q-p)$. A full table exists exactly if $a=m$ or $a$
divides neither $m$ nor $m+1$. For the twice-through walk with a
mask, $a=m$ is required and the mask must itself be a row. At
$3/17$ and width eight, the even taps recover 14 rows and the
[optimal list](../../scripts/tiling/TapDomino.lean) recovers 15. Determine
the maximum below $2m$ for the other excluded slopes. Test how much
of the slope and the mask can be recovered from the row set alone.

The [finite orbit](../proofs/finite-switch.md) at $\sqrt{6-\sqrt5}$
already supports the [two four-bit experiments](../proofs/switch-plate.md).
With centered witnesses every walk fits through width 13.
[Moving the lines independently](../proofs/movable-cut.md) raises
that limit to 16. At width 17 a retraced walk gives 18 different
readings. [All 34 are impossible](../proofs/movable-cut-bound.md).
Determine the most that can coexist. Test how far a single
displaced center lets every walk fit.

In a separate [392-letter example](../proofs/two-disk-patterns.md#a-decoder-that-needs-more-than-ten-sites)
some finite list of tests suffices but ten fixed sites always fail.
Test adaptive choice against the same code. Count the required bits
of registration and hold the radius fixed within each sector.

At radius four a [unique pair](../proofs/walls-patch-frequency.md) can have
zero frequency. Find the smallest supplementary occurrence record that
resolves the ambiguity left by [averaged correlations](https://arxiv.org/abs/0901.4381).
Test its stability under a missing region, unknown calibration and noisy
registration. Compare the [reciprocal crop bound](../proofs/walls-chart-margin.md)
with indistinguishable crops at changes of order $1/N^2$. Keep the data
and error model fixed when comparing rates.

For [exterior records](../proofs/physics-exterior.md), a new test center
of norm $L+\eta$ after centers of norm at most $L$ has slack at least
$\eta$ at the outward contact. Compare visible arcs at exposure with
jumps of the completed word by checking both adjacent affine formulas.
The [hidden fan](../proofs/physics-hidden.md) is a control. For interior
motion use [three paths](../proofs/physics-boundary.md) to bound the cost
of localizing a returning word about a critical seed. A covering radius
supplies an address. Test uniqueness and transport between neighbors.

The [paired plate](../proofs/movable-plate.md) draws all 71 sites, the
two cuts exchanging one link and the collinear obstruction. Its
[independent check](../proofs/referee-report-movable-cut.md) includes
a separate exact enumeration and direct comparison with the SVG.

## 3. How much placement is recoverable?

Labelled wire entropies determine undirected multiplicities. Can a
receiver recover interval ends from projection thresholds and directions
before integration? Test coincident projections and zero-length edges.
With integrated subwindow values alone, a flexible graph can remain.
List the labels and coordinates supplied to the receiver.

For [arithmetic tensor geometry](../orbit-tensors.md), test whether a
single summand recovers many ranks on actual orbit windows with both
norm and divisibility errors. Bound the retained fraction uniformly in
depth. Compare [nested or disjoint cuts with crossing cuts](../review/information.md#when-one-summand-must-carry-many-cuts)
and the [direct sum obstruction](../proofs/tensor-spectral.md). A useful
alternative is to replicate a fixed task and charge for regrouping sites.
Use the [four-site orbit example](../proofs/support-menu.md#two-crossing-cuts-on-actual-orbits)
as an exact control, including its realization on two dense orbits.

For [replicated crossing cuts](../proofs/crossing-power.md) the exact rank
fraction depends on whether a line is shared by all copies. For
[separated sites in a fivefold orbit](../proofs/separated-masks.md),
one arrangement realizes precisely the prefixes among the oriented
two-choice cuts. Adjacent ranks identify each bit of a labelled term.
With sides exchangeable in each copy, [a new placement](../proofs/cut-synthesis.md)
realizes the [common table](../proofs/pattern-synthesis.md) exactly.
The [normalized rank guarantee](../proofs/cut-synthesis-rank.md)
is $1/4$ for even size and $1/2$ for odd size. This is [sharp over
all placements](../proofs/cut-discrepancy.md) for the specified partitions.
A single choice after seeing the placement works across all admissible
lines. Test which smaller menus still attain equality. With one observation per
row, [forgetting labels](../../scripts/reviews/CutReview.lean) makes complementary
terms indistinguishable. Which other ambiguities persist?

With the labels retained, [four or five lines](../proofs/rank-gaps.md)
can be optimal at width five, even at the same number of available
partitions. Some placements save a logarithmic number of reads.
Bound the saving for overlapping cycles in the graph of measurement
gaps. At minimum width $m=2k$, protecting dimension $k\ge2$ from
each known single loss [forces at least $m$ rank measurements](../proofs/rank-qutrit.md)
for identification among all $2^m$ terms. A complete walk
suffices. Even on a wider register, [at least $4k-2$ sites](../proofs/off-line.md)
must lie outside each line. Two rows of a square lattice attain
this bound at width $2k$. How much does one additional bit
change the cost of learning the hidden term?

On the [same lattice sites](../proofs/strip-labels.md), changing the
labels on $d$ chosen pairs leaves all optimal one-erasure encoders
unchanged. It reduces the number of distinct rank profiles to
$3^d4^{k-d}$ and the minimum number of predetermined reads for the
profile to $2k-d$. Can adapting later queries to the earlier ranks
improve this cost?

## 4. How does the memory fail?

Fix an encoder before the loss. Specify exactly which tensor factors are
discarded, any location flag, the surviving operations and the error
criterion. For each family from 11, exhibit a decoder or prove a capacity
bound. Test logical coherences as well as basis probabilities. Copying
[one occupation bit](../proofs/physics-site-decoder.md) and tracing out a
region define different channels. Report [hit probability alongside
conditional confidence](../proofs/physics-lens-projector.md).

At three physical qubits the [sharp Bell overlap](../proofs/spin-flip.md)
for one encoded qubit is $(2+\sqrt3)/4$ against the worst single loss
whose position is disclosed. The [same six words](../../scripts/tiling/SpinFlip.lean)
are exactly the partition choices in a fivefold cut experiment.
The encoder amplitudes and recovery operations are supplied separately.
Every optimal encoder leaks the same squared matrix discrepancy $1/6$
at each bit. With [any finite reference](../proofs/spin-reference.md)
the optimal worst-input overlap stays $(2+\sqrt3)/4$. One decoder per
loss simultaneously minimizes the worst probability gap at $(2-\sqrt3)/4$
and the full diamond norm at $(2-\sqrt3)/2$. Which encoders attain
equality? The [order of the survivors](../proofs/hidden-spin.md)
matters even when their labels are hidden. In cyclic order the
original encoder guarantees Bell overlap $(4+\sqrt3)/12$ at best.
Local phases make both columns transform by the same scalar, so
a single decoder then achieves all three disclosed optima. For
that rephased encoder, sending survivors in increasing site order
instead gives sharp fidelity $1/2$, probability gap $1/2$ and full
diamond norm $1$. Only the middle loss reverses the two outputs.
Can a different encoder attain the cyclic optimum in increasing
order? For the [three paired matrices](../proofs/spin-quartic.md)
of the four-qubit state, switching conventions reverses one
determinant and preserves a degree-four trace at each loss.
Test whether equality in the recovery bounds forces all three
traces to equal the same nonzero multiple of the corresponding
determinants. With zero quadratic trace and invertible middle
matrix, this would rule out a common optimal decoder.

For [consecutive returns](../proofs/factor-quantitative.md), the
[golden construction](../proofs/golden-leak.md) matches the inverse-square
order of the one-site probability gap on one fixed path. The [four-branch decoder](../proofs/golden-bell.md)
gives optimal Bell failure of order $n^{-4}$ at the worst known site
for $m$ proportional to $n$. Find the leading constant and test a
decoder that does not know the lost site. Determine
which slopes allow both probabilities at each site to stay bounded
away from zero, including slopes approaching a rational limit.

At nine sites the [three-class code](../proofs/one-chart-code.md) attains
the support bound. Its 127 correctable sets include some four-site
losses. Compare a loss of one whole class with a loss of one bit in
each class, then inject imperfect registration and test stability of
the surviving logical observables. State whether the receiver knows
the registration error.

Use the [finite burst code](../proofs/physics-code.md) as a control. Its
$12m$ qubits protect one logical qubit against any known burst of
$2m+1$ sites. At $2m+2$ some burst leaks a basis distinction. Test two
separated losses of the same total size. For unequal blocks the sharp
threshold and diamond error through a full period have a written proof.
When retained rows coincide the histogram decoder loses its guarantee.
Determine the best recovery error there.

## 7. Which sparse signals survive cancellation?

For a summable signal $c$ of mass at most $M$, let $\varepsilon$ bound
the absolute value of $\sum_j w_j c(z-a_j)$ uniformly in $z$. Seek the
least natural power $p$ for which, at every tap $b$ and point $x$,
$$
 |w_b|\,|c(x)|^p \le C_m\,\varepsilon M^{p-1}
$$
holds uniformly over $m$ distinct positions and complex weights. For
[equally spaced positions](../review/inversion.md) the sharp power is $m$.
For [arbitrary masks](../proofs/walls-mask-power.md) with $m\ge3$,
the [three-tap estimate](../proofs/triangle-uniform.md) and elimination
give $m\le p\le3\cdot 2^{m-3}$. Thus $p=3$ at three taps, including
when the weights vary through strict triangles. The first open case
here is four taps, with $4\le p\le6$.
The [cubic bound with sharp constant one](../proofs/equal-walk.md)
holds for any finite mask with one magnitude at least the sum of all
the others. For three equal magnitudes, [keeping the complex phases](../proofs/mask-variance.md)
gives the sharp power two with constant 16. Determine the best constant.
A [right isosceles triangle](../proofs/mask-right.md) of magnitudes also
has sharp power two, with sufficient constant $32(2+\sqrt2)$.
For [every fixed strict triangle](../proofs/triangle-filter.md) of magnitudes
and $M=1$, the optimal exponent in $|c(x)|\le C\varepsilon^\alpha$
is $1/2$ uniformly in positions and phases. It is $2/3$ for each
individual mask whose two shifts from one site have no nonzero integer
relation. For instance the line with positions $0,1,\sqrt2$ achieves
the second exponent. [Two geometric sums](../proofs/triangle-majorant.md)
control the small values of the mask. For normalized magnitudes
$A\ge B\ge C>0$ and gap $g=B+C-A>0$, the quadratic estimate has a
constant bounded by an absolute multiple of $\sqrt{C/g}$. The
[family at $0,1,3$](../../TDCSG/Walls/TriangleUniformAngle.lean) with
weights $2,-3+\eta,1$ attains this order as $\eta$ tends to zero.

Fix the three sites and allow the weights to vary. A quadratic bound
with one constant for all weights [holds exactly when](../proofs/triangle-dependent.md)
the two displacements from the first site are independent over the
integers. This equivalence survives restriction to strict triangles.
Thus even on a single line the sites $0,1,\sqrt2$ and $0,1,3$
give different answers. Test what finite precision can distinguish
as the irrational displacement approaches a rational one.
Padding a long progression with zeros makes its length part of the bound.
Keep the exponent separate from the best constant and distinguish peak
recovery from recovery in total variation. Compare the [small-value
estimate](../review/inversion.md#lawtons-finite-frequency-question) with
sparse residue recovery in 10.

An arithmetic clock warrants a test only with independently fixed time,
operator and projection. Predict a held-out trace with multiplicities
and prove convergence. For [scalar readings](../proofs/physics-primes.md),
check missing primes, Frobenius orbits and prime powers against the
[explicit formula](https://arxiv.org/pdf/1708.04122#page=17).
[Fourier block estimates](../proofs/physics-spectral.md) at fixed return
count can deteriorate near rational approximations.

## 8. What does simultaneous control cost?

Two [fixed logistic turns](../proofs/smoothing-sigmoid-access.md) under
the stated hypotheses steer any finite list of distinct inputs near
arbitrary destinations with one forward word. Use the
[run and packing bounds](../proofs/smoothing-shared-cost.md) to test
how much switching centers saves. On the explicit pair, close the gap
between logarithmic and linear growth. For many seeds seek a constructive
upper bound at fixed minimum separation, tolerance and widths.
Compare [finite steering with limits of sequences](../review/dynamics.md#smoothing-and-simultaneous-control).
Track width and iteration count separately in entropy and escape tests.
For mixing, measure convergence for a specified random walk. The
[written obstruction](../review/dynamics.md#why-strong-mixing-fails)
rules out strong mixing of the full infinite disk action.

For a second pair with opposite signs, [switching gives logarithmic
separation cost](../proofs/switch-growth.md) on one family of inputs.
Test the persistence of the expanding direction under changes of
width and radius. Can one steer the separated pair to prescribed
destinations at a comparable cost? Compare local growth with symbolic
dynamics on a compact invariant set before drawing entropy conclusions.

At common positive rotation and narrow width $h$, [the compact
two-sided layer](../proofs/rim-trace.md) has entropy $\log 9$ per full
word and $9^m+1$ points fixed by the $m$th iterate for $m>0$. At [fixed resolution](../proofs/rim-resolution.md)
$0<\varepsilon\le7/10$ and sufficiently small $h$, only the signs
remain distinguishable. The growth rate is $\log2$. At resolution
$ch$ for fixed $0<c\le1/8$, both incident marks are resolved and
the rate is $\log9$. At [intermediate resolution](../proofs/rim-scale.md)
$0.73h\le\varepsilon\le0.76h$ and $0<h\le10^{-4}$, the sign and
both large-stay flags are readable. With $m>0$ observations in $c$
known runs, the maximum strictly separated family has size
$8^c7^{m-c}$. The consecutive growth rate is $\log7$.

If one of $m+1$ consecutive observations [disappears](../proofs/rim-deletion.md)
and its position is unknown, the maximum separated family has
order $7^m/(m+1)$ at this intermediate tolerance and $9^m/(m+1)$
when $134h^2<\varepsilon<h/4$ and $0<h\le10^{-2}$. Different
records may lose different observations. For two original observations
the exact maxima are eight and fourteen respectively. Test two
unknown deletions and perturbed profiles before extrapolating
beyond this layer.

Now allow an [unknown cyclic shift](../proofs/rim-shift.md) after
one loss. Write $N$ for the original number of readings and let
$d$ be seven or nine at the respective calibrated resolutions.
For an unrestricted window the order $d^N/N$ holds in Lean when
$N+1$ is prime. When $N+1$ is composite Lean gives a lower bound
with an additional factor $N+1-\varphi(N+1)$ in the denominator.
The all-length estimate uses a separate written argument. Two
[physical records of length thirteen](../../scripts/smoothing/RimShift.lean)
explain one difficulty. Their integer rise weights agree for
every numbering of the alphabet, and they collide only when the
survivors can rotate.

If the intact record must be legal in **every** rotation, the
[upper bound](../proofs/rim-shift-upper.md) and the
[centered construction](../proofs/rim-centered.md) give order
$d^N/N^2$. This closing condition on the observed symbols does
not require the seed to be periodic. The construction uses a strict
minimum of centered partial sums to mark the start after any one
loss. Test how this choice of origin survives several losses and
measurement error.

## 9. What would certify the first radius?

A half turn admits an [exact reduction](../../TDCSG/Tensor/CapacitySynthesisMixed.lean).
For $n\ge3$ noncrystallographic the first infinite radii obey
$R_{2,n}=R_{n,2}=2R_{n,n}$. The sign of an unfolded point selects
which of the two equal disks supplies the next rotation. A change of
sign costs a half turn. At radii $h\ge0$ for the half turn and $2s$
for the other turn, $4s^2\le h^2+4$ suffices for every switch in
the overlap. For $n\ge5$ the [closed window](../proofs/half-window.md)
$h\le2\sin(2\pi/n)$ gives a uniform bound of $n(1+32n^2)$ points
per orbit even if the other radius is arbitrarily large. The [finite frame test](../proofs/finite-window.md)
gives a strictly larger algebraic endpoint through which finiteness
holds. At seven the test seeks 153,763 distinct affine maps, counting
all accessible maps from one seed. Their images can coincide.
The bound of 153,762 sites holds strictly below that endpoint.
The test has yet to be evaluated numerically.

More generally let $m,n\ge2$ have noncrystallographic common order.
The smallest left radius $H$ allowing an infinite orbit for some
right radius is attained at right radius $H+2$. Finite tests give
nondecreasing algebraic lower bounds converging to $H$. Every term
is strictly below $H$, even if $H$ itself is algebraic. Seek a
quantitative estimate on this gap or a different certificate for
equality. Compare the half-turn polygon with mixed orders at which
both generators have order at least three.

At seven the [centered certificate](../proofs/physics-seven.md) gives an
upper bound. Seek three contacts on an infinite orbit at the actual
first radius, or a limiting model disk of positive scale with legal
words throughout. A [finite choice of mixed words](../proofs/critical-mixed-chord.md)
executing an irrational chord at that radius implies algebraicity.
The [interval certificate](../proofs/interval-trap.md) permits any finite
cover with translating words and no nonempty sum of available steps
equal to zero. Cut positions and length can vary. At seven, three
rationally independent translations with overlapping images yield
an algebraic optimum strictly above onset. A [directed cover](../proofs/directed-trap.md)
permits cancellations that the chosen transitions cannot follow.
The sevenfold example even has a legal cycle when all seam choices
are allowed. Grouping consecutive words there gives two ordinary
returns. On a single [sevenfold segment](../proofs/cubic-itinerary.md)
above $1.623576155884372$, four words support both ordinary
two-word motion and a path whose jumps on every infinite subsequence
of marks have rational rank three. The latter chooses one slope at
the square steps and the other elsewhere. In the same radius range,
[four words on a planar tile](../proofs/cubic-torus.md) give the
deterministic rule $(x,y)\mapsto(x+a,y+a^2)$ modulo one, for any
irrational $a\in(0,1)$ in the real cubic field of order seven.
At each point just one of the four words ends in the half-open tile.
Checking only the endpoint of two words [can miss the first
choice](../proofs/referee-report-cubic-torus.md). The exchange marks
are dense up to the edges and every infinite subsequence
has [rational jump rank three](../proofs/cubic-torus-rank.md). For
$\varphi(n)=6$, if onset is nonalgebraic, each infinite critical seed
supports the segment or the tile construction in every enlargement.
Test whether positive scale and a bounded word list persist at onset.

For a proposed menu fix the slope and chord vector. Bound the minimum
over bases from below, testing both closed phase intervals. A minimum
above the certified upper bound rules out the menu. A candidate inside
the [known interval](../review/radii.md#algebraicity-and-what-would-settle-it)
still needs a matching lower bound for the first radius.
Compare mixed orders and separate the first infinite orbit from universal
infinitude. For [square-tiled returns](../suspension.md), certify that every
proper prefix avoids the section before claiming a first return.

## 10. Which finite readings detect continuation?

Distinguish [transport of an input coordinate, continuation of an analytic
branch and a change of output](../review/continuation.md#a-loop-can-return-three-different-things).
Specify the observed data and test a [finite
branch detector](../proofs/holonomy-branch-detector.md) under explicit
degree or jet bounds. For [Mahler residues](../review/continuation.md#which-sampled-poles-suffice),
use the [threshold for mixed progressions](../proofs/support-menu.md#when-two-incomplete-progressions-suffice).
Minimize the total sample count and bound precision at fixed degree and
height. Compare rational coefficients with intermediate number fields.
Separate finite matrix recovery from the transcendence argument.

At base 32, [one row](../proofs/mahler-phase.md) detects chain totals
through degrees 1, 3 and 15 for complex, real and rational inputs.
For a [field embedded in the complex numbers](../proofs/mahler-field.md),
count the distinct conjugates of the phases over that field. With
base 512, modes $1,10,19,28$ recover the chain totals through degree
seven over $\mathbb Q(\zeta_3)$. An entire progression misses a
degree-eight example. For the six primitive starts at stride nine,
[whole-row distance](../proofs/mahler-distance.md) is six at degree
cap seven and three at cap eight. Each row has four readings at
both caps. At cap eight the [individual sample distance](../proofs/sample-distance.md)
is twelve. Any thirteen readings suffice. Five suffice in a suitable
pattern. Among twelve readings the [only ambiguous choices](../proofs/phase-distance.md)
are the two full phase classes modulo three. Any ten meeting both classes
recover the polynomial over $\mathbb Q(\zeta_3)$. On one
such choice a coefficient can stay equal to one while all readings
approach zero. Formalize the written criterion for at least ten readings.
Stable inversion is possible exactly when the readings meet at least
four distinct residues modulo nine.

## 11. Which erasures can a tiling code survive?

**A control with unrestricted placement.** A logical space of dimension
$k\ge2$ with exact recovery after one disclosed loss costs $8k$ distinct
sites on [every infinite orbit](../proofs/capacity-synthesis.md) in the
binary affine model. The [two-copy construction](../proofs/orbit-sweep.md)
allows the grouping to encode a chosen order of bit changes. The
mechanism uses neither substitution nor tile adjacency. To detect
an advantage from a particular tiling, fix the placement rule, the
labels visible to the decoder and the physical error model. Compare
the allowed word lengths and precision at matched site counts.

**Exact support bound.** Take a finite set of qubits and an isometric
encoder $V$ of logical dimension at least two supported on computational
basis strings in $F$. Allow no extra registers. Let $d$ be the least
number of sites supporting an operator $A$ with nonscalar compression
$V^*AV$. Equivalently, $d$ is the smallest size of a known erasure
that defeats [exact recovery](../../TDCSG/Tiling/DistanceRecovery.lean).
The Vapnik–Chervonenkis dimension of $F$ is the largest number of sites
on which its rows realize every binary pattern. The
[support theorem](../../TDCSG/Tiling/Shatter.lean) gives
$$
 d\le \operatorname{VCdim}(F).
$$
On a smallest set admitting a nonscalar compressed pattern projector,
any nonscalar outcome has another such outcome differing only at a
specified site. For binary symbols this gives every pattern. For any
finite alphabet it gives a [pseudocube](https://arxiv.org/pdf/2203.01550#page=5)
and the analogous bound by the Daniely–Shalev-Shwartz dimension.
Compare the [Knill–Laflamme conditions](https://arxiv.org/abs/quant-ph/9604034)
and [support and degree bounds](https://arxiv.org/abs/2510.13705).
Seek sharp examples and quantitative versions for approximate recovery.

**Return strings.** At a fixed slope, [contiguous factors](../proofs/factor-leak.md)
force $d=1$, while a common sampling schedule gives $d\le2$ and the
four times $0,2,5,7$ attain equality. The same four eight-bit strings
occur at $8/13$. Characterize which time sets support a qubit with
$d=2$. Compare the minimum span, sensitivity to missing a return and
which logical observables survive if the unused registers were first
prepared and then lost. Require a disk realization for claims about
rotation orders.

**Which geometric resource limits the code?** For two orders at
least two with least common multiple 3, 4 or 6, the [primitive directions](../proofs/growth-grid.md)
and [lattice bound](../proofs/growth-upper.md) give quadratic growth
in the common radius. With [two half turns](../proofs/growth-half.md)
the first radius for dimension $k\ge2$ has infimum $8k-2$ and no
minimum. These comparisons allow arbitrary precision. Require each
cut to clear every site by at least $\epsilon$. For available sites
dense in a ball of radius $R>0$ and confined to it, the
[sharp criterion](../proofs/clearance-lower.md) is
$\epsilon<R\sin(\pi/(4k))$ for $\epsilon>0$ and $k\ge2$.
Can one placement realize both the prescribed clearance and the
full adaptive rank experiment? Compare angular resolution,
minimum site spacing and orbit word length separately.

**How many logical states fit?** The [common table](../proofs/pattern-synthesis.md)
has $2m$ rows on $m$ sites. For $m\ge2$, the [exact maximum](../proofs/pattern-capacity.md)
under all single-site erasures is $\lfloor m/2\rfloor$ logical states.
For even $m\ge4$, [every maximizer](../proofs/pattern-rigidity.md)
uses one parity of complementary pairs up to phases and changes of
logical basis. Every loss of two or more sites defeats exact decoding.
The [star table](../proofs/star-capacity.md), also with $2m$ distinct
rows, has dimension one through six sites and two from seven
onward. It uses four separated prefixes and a free final bit for
the qubit construction. For $m\ge6$ the [maximum over all switch
orders](../proofs/switch-code.md) is $\lfloor m/2\rfloor$, allowing
repeated rows, fixed bits and arbitrary complex amplitudes. At six
sites a second order attains three on a different table. Classify
all maximizing orders. At three sites [the six-row code](../proofs/spin-flip-example.md)
achieves optimal Bell overlap even among unrestricted isometric
encoders. The [corrected channel](../proofs/referee-report-spin-flip.md)
is depolarizing for the exhibited decoders. Specify site order and
metric before transferring a connected-loss guarantee
between a temporal observation and a spatial crop.

**Geometric bound.** Fix the internal addresses and a common radius
$r\ge 2\sqrt{4-\sqrt5}$. A [fivefold chart](../../TDCSG/Walls/StarModel.lean)
may use a different seed and index on each row. The
[window](../../TDCSG/Walls/OrbitMeterWindow.lean) then varies by a common
offset. The [pattern count](../proofs/two-disk-patterns.md) gives at most
249 records on eight sites, with rim contacts included. Hence
$d\le\operatorname{VCdim}(F)\le7$. Seek the largest shattered set
and the largest attainable distance separately. Test what changes
if the radius varies or the registration is hidden.

**Compare orders at fixed resolution.** The [physical orbit test](../proofs/physical-support.md)
uses eight shifts for the three repeated bits. At common $r\ge680$,
$(3,6)$ and $(3,4)$ both supply the nine-site support. Only the
second pair supports arbitrarily many copies at this radius. Its
combined order is twelve. Even a small positive minimum spacing
bounds both lists. Compare the attainable copy count at spacing
$\delta$ and signed word budget $L$ on both sides. Keep track of the
cost of deciding orbit membership. Test whether a geometric erasure
distinguishes the ordered lists after fixing the same code and scale.

**Pair the bounds with a code or obstruction.** The
[six-site comparison](../proofs/support-menu.md#six-sites-one-encoder)
supplies a test where the marks carry all the information. A
[single chart](../proofs/one-chart-code.md) also supplies the support
of this encoder and its nine-qubit version at selected translations.
Test an intrinsic rule for choosing the translations and compare a
periodic array carrying the same eight local rows. Use the same support
family for the distance test and a finite normalized code. Fix physical
and logical dimensions, alphabet, scale, registration, preparation cost
and allowed operations. Give the receiver the erased sites in both tests.
Compare the worst connected erasure with scattered erasures of equal
cardinality on the same encoder. Include the worst unrestricted set.
Define adjacency, report diameter and distinguish a disk from a connected
set in the tile graph. For privacy, trace out the **survivors** and check
that lost states agree for all basis inputs and cross terms vanish.
For recovery, trace out the **lost sites** and decode the survivors. Try
the [finite patch decoder](../../TDCSG/Physics/CodePatch.lean) or exhibit
a specific leaked distinction. Compare [Li and Boyle](https://arxiv.org/abs/2311.13040)
with the [disk models](../review/information.md#what-transfers-from-quasicrystal-codes).

- Contrast a periodic lattice and Wang tiles on a fixed square grid with
  cut-and-project supports such as Penrose and Ammann–Beenker. Separate
  tile labels from bare occupancy. Compare crystallographic orders 3, 4
  and 6 with orders 5, 8, 10 and 12 using the actual lifts from 1.
  Include an exterior control.
- For [Batle and Bednorz's](https://arxiv.org/abs/2607.15326)
  [Hat](https://arxiv.org/pdf/2607.15326#page=8) and
  [Spectre](https://arxiv.org/pdf/2607.15326#page=12) questions, exhibit two legal
  tilings of the same type agreeing outside a bounded region or rule them out. Include
  singular tilings. A finite patch pair must extend globally. Test which
  colored defects can survive uncolored observation. The [exploratory
  calculation](../review/unfinished.md#can-a-monotile-hide-a-bounded-change)
  settles neither question.

## Targeted consultations

**5. Which observable algebra survives?** For 3, test whether disk probes
recover a proposed boundary ordering. For 4, classify recoverable operators
when several sectors share a visible label in the [two-detector example](../proofs/physics-holography.md).
Compare [Almheiri, Dong and Harlow](https://arxiv.org/abs/1411.7041) and
[hyperinvariant networks](https://link.springer.com/article/10.1038/s41467-023-42743-z)
only with an explicit encoder, region and algebra.

**6. What would make the spin sign physical?** For 4, compare coherent
paths at a common endpoint, fixing frame data at cone points and
[fermionic parity](https://arxiv.org/abs/2006.03087). Fix the ambient
modes and metric across radii. Compare coupled neighbors with the
constant-gap disjoint pairs and cuts with zero wire entropy. For 8, test
the effect of a specified lift on a dynamical observable or mixing rate
under a fixed walk. See [spin and dynamics](../review/dynamics.md#spin-fermion-modes-and-thresholds).
