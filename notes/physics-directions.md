# Questions after the disk experiments

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../LICENSE)

These are proposed tests following [the paper](physics.md) and the
[mathematics review](mathematics-review.md). Numbers follow the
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

1. **Geometry.** Realize the [fivefold rhombs](../TDCSG/Walls/PentagridTiling.lean)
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
   [patch decoder](../TDCSG/Physics/CodePatch.lean). Check recovery of
   cross terms and compare with the same experiment after forgetting
   marks. Distinguish information supplied by the encoder from information
   forced by disk motion.

**Shared results.** Use the [tile library](../TDCSG/Tiling.lean) and
[worked examples](proofs/tiling-foundation.md) to test a proposed
extension. The [proof checks](../scripts/TilingReview.lean) and
[enumeration](../scripts/TilingPlate.lean) exercise the public interface.

**Handoff.** Require a fresh downstream example, an adverse case,
an axiom audit and kernel replay. Send the geometry and motion hypotheses
to 1, the readout and decoder to 4 and the common family of observations
to 11. The [distance test](#11-which-erasures-can-a-tiling-code-survive)
remains a separate research question.

## 1. Which patches does the dynamics select?

Above the first fivefold threshold, [every finite cyclotomic pattern](proofs/physics-cloud.md)
occurs after sufficient contraction. For [Hearn's observation](https://youtu.be/uHyO7eVun08)
fix the seed, scale, origin, signed word budget and selection rule before
viewing the overlay. At criticality record weight-zero labels, internal
radius, edge multiplicities and least strict cost on a specified word ball.
Test whether the rule selects between overlapping A and B while rejecting
the unmatched fan X. Seek a pair with the same local data requiring
different decisions. Compare paths along genuine edges with unused pairs
of equal displacement on [held-out patches](review/windows.md#verification-and-next-tests).

For eight and twelve directions use the [finite-window bounds](proofs/physics-lattice.md)
to identify the orbit lifts and translation ideals. At seven a single
complex conjugate misses part of the internal space. Supply 11 with the
legal sites, paths, scale and [exterior controls](review/windows.md#exterior-rotations-and-selecting-vertices).

## 2. Can visibility be quantified?

At radius four a [unique pair](proofs/walls-patch-frequency.md) can have
zero frequency. Find the smallest supplementary occurrence record that
resolves the ambiguity left by [averaged correlations](https://arxiv.org/abs/0901.4381).
Test its stability under a missing region, unknown calibration and noisy
registration. Compare the [reciprocal crop bound](proofs/walls-chart-margin.md)
with indistinguishable crops at changes of order $1/N^2$. Keep the data
and error model fixed when comparing rates.

For [exterior records](proofs/physics-exterior.md), a new test center
of norm $L+\eta$ after centers of norm at most $L$ has slack at least
$\eta$ at the outward contact. Compare visible arcs at exposure with
jumps of the completed word by checking both adjacent affine formulas.
The [hidden fan](proofs/physics-hidden.md) is a control. For interior
motion use [three paths](proofs/physics-boundary.md) to bound the cost
of localizing a returning word about a critical seed. A covering radius
supplies an address. Test uniqueness and transport between neighbors.

## 3. How much placement is recoverable?

Labelled wire entropies determine undirected multiplicities. Can a
receiver recover interval ends from projection thresholds and directions
before integration? Test coincident projections and zero-length edges.
With integrated subwindow values alone, a flexible graph can remain.
List the labels and coordinates supplied to the receiver.

For [arithmetic tensor geometry](orbit-tensors.md), test whether a
single summand recovers many ranks on actual orbit windows with both
norm and divisibility errors. Bound the retained fraction uniformly in
depth. Compare [nested or disjoint cuts with crossing cuts](review/information.md#when-one-summand-must-carry-many-cuts)
and the [direct sum obstruction](proofs/tensor-spectral.md). A useful
alternative is to replicate a fixed task and charge for regrouping sites.
Use the [four-site orbit example](proofs/support-menu.md#two-crossing-cuts-on-actual-orbits)
as an exact control, including its realization on two dense orbits.

## 4. How does the memory fail?

Fix an encoder before the loss. Specify exactly which tensor factors are
discarded, any location flag, the surviving operations and the error
criterion. For each family from 11, exhibit a decoder or prove a capacity
bound. Test logical coherences as well as basis probabilities. Copying
[one occupation bit](proofs/physics-site-decoder.md) and tracing out a
region define different channels. Report [hit probability alongside
conditional confidence](proofs/physics-lens-projector.md).

Use the [finite burst code](proofs/physics-code.md) as a control. Its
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
[equally spaced positions](review/inversion.md) the sharp power is $m$.
For [arbitrary masks](proofs/walls-mask-power.md) the known range is
$m\le p\le 2^{m-1}$. Decide between three and four for three taps.
Padding a long progression with zeros makes its length part of the bound.
Keep the exponent separate from the best constant and distinguish peak
recovery from recovery in total variation. Compare the [small-value
estimate](review/inversion.md#lawtons-finite-frequency-question) with
sparse residue recovery in 10.

An arithmetic clock warrants a test only with independently fixed time,
operator and projection. Predict a held-out trace with multiplicities
and prove convergence. For [scalar readings](proofs/physics-primes.md),
check missing primes, Frobenius orbits and prime powers against the
[explicit formula](https://arxiv.org/pdf/1708.04122#page=17).
[Fourier block estimates](proofs/physics-spectral.md) at fixed return
count can deteriorate near rational approximations.

## 8. What does simultaneous control cost?

Two [fixed logistic turns](proofs/smoothing-sigmoid-access.md) under
the stated hypotheses steer any finite list of distinct inputs near
arbitrary destinations with one forward word. For two nearby seeds and
separated targets, derive a length lower bound from derivatives and
seek a constructive upper bound. Specify the input separation, bounded
target region, tolerance and widths. Then vary the number of seeds.
Compare [finite steering with limits of sequences](review/dynamics.md#smoothing-and-simultaneous-control).
Track width and iteration count separately in entropy and escape tests.
For mixing, measure convergence for a specified random walk. The
[written obstruction](review/dynamics.md#why-strong-mixing-fails)
rules out strong mixing of the full infinite disk action.

## 9. What would certify the first radius?

At seven the [centered certificate](proofs/physics-seven.md) gives an
upper bound. Seek three contacts on an infinite orbit at the actual
first radius, or a limiting model disk of positive scale with legal
words throughout. Test whether a [finite affine menu](review/radii.md#algebraicity-and-what-would-settle-it)
executes an irrational rotation on a chord at that radius, or identify
an obstruction to any such menu. Keep the slope fixed across all phases,
including contact. Use numerical refinements to distinguish mechanisms.
Compare mixed orders and separate the first infinite orbit from universal
infinitude. For [square-tiled returns](suspension.md), certify that every
proper prefix avoids the section before claiming a first return.

## 10. Which finite readings detect continuation?

Distinguish [transport of an input coordinate, continuation of an analytic
branch and a change of output](review/continuation.md#a-loop-can-return-three-different-things).
Specify the observed data and test a [finite
branch detector](proofs/holonomy-branch-detector.md) under explicit
degree or jet bounds. For [Mahler residues](review/continuation.md#which-sampled-poles-suffice),
use the [threshold for mixed progressions](proofs/support-menu.md#when-two-incomplete-progressions-suffice).
Minimize the total sample count and bound precision at fixed degree and
height. Compare rational coefficients with intermediate number fields.
Separate finite matrix recovery from the transcendence argument.

## 11. Which erasures can a tiling code survive?

**Exact support bound.** Take a finite set of qubits and an isometric
encoder $V$ of logical dimension at least two supported on computational
basis strings in $F$. Allow no extra registers. Let $d$ be the least
number of sites supporting an operator $A$ with nonscalar compression
$V^*AV$. Equivalently, $d$ is the smallest size of a known erasure
that defeats [exact recovery](../TDCSG/Tiling/DistanceRecovery.lean).
The Vapnik–Chervonenkis dimension of $F$ is the largest number of sites
on which its rows realize every binary pattern. The
[support theorem](../TDCSG/Tiling/Shatter.lean) gives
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

**Proposed geometric bound.** Fix one registration, radius
$r\ge 2\sqrt{4-\sqrt5}$ and [fivefold chart](../TDCSG/Walls/StarModel.lean).
Vary only a common planar offset. Record binary occupancy of each site in
the [union of the two closed disks](../TDCSG/Walls/OrbitMeterWindow.lean).
For $m$ sites the offset tests use at most $2m$ boundary circles. Test the
conjecture $\operatorname{VCdim}(F)\le7$ by bounding the number of patterns
on any eight sites strictly below $256$. Counting open regions alone
can miss boundary ties. Test whether one small enlargement to make all
pattern witnesses strict justifies the proposed bound $242<256$. Include
tangencies, multiple intersections and coincident circles. Extra radii,
hidden labels or a retained address register would change the family.
The geometric estimate needs its own proof.

**Pair the bounds with a code or obstruction.** The
[six-site comparison](proofs/support-menu.md#six-sites-one-encoder)
supplies a test where the marks carry all the information. Seek a family
whose legality follows from an actual disk system. Use the same support
family for the distance test and a finite normalized code. Fix physical
and logical dimensions, alphabet, scale, registration, preparation cost
and allowed operations. Give the receiver the erased sites in both tests.
Compare the worst connected erasure with scattered erasures of equal
cardinality on the same encoder. Include the worst unrestricted set.
Define adjacency, report diameter and distinguish a disk from a connected
set in the tile graph. For privacy, trace out the **survivors** and check
that lost states agree for all basis inputs and cross terms vanish.
For recovery, trace out the **lost sites** and decode the survivors. Try
the [finite patch decoder](../TDCSG/Physics/CodePatch.lean) or exhibit
a specific leaked distinction. Compare [Li and Boyle](https://arxiv.org/abs/2311.13040)
with the [disk models](review/information.md#what-transfers-from-quasicrystal-codes).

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
  calculation](review/unfinished.md#can-a-monotile-hide-a-bounded-change)
  settles neither question.

## Targeted consultations

**5. Which observable algebra survives?** For 3, test whether disk probes
recover a proposed boundary ordering. For 4, classify recoverable operators
when several sectors share a visible label in the [two-detector example](proofs/physics-holography.md).
Compare [Almheiri, Dong and Harlow](https://arxiv.org/abs/1411.7041) and
[hyperinvariant networks](https://link.springer.com/article/10.1038/s41467-023-42743-z)
only with an explicit encoder, region and algebra.

**6. What would make the spin sign physical?** For 4, compare coherent
paths at a common endpoint, fixing frame data at cone points and
[fermionic parity](https://arxiv.org/abs/2006.03087). Fix the ambient
modes and metric across radii. Compare coupled neighbors with the
constant-gap disjoint pairs and cuts with zero wire entropy. For 8, test
the effect of a specified lift on a dynamical observable or mixing rate
under a fixed walk. See [spin and dynamics](review/dynamics.md#spin-fermion-modes-and-thresholds).
