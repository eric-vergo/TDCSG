# Two-disk research brief

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Start with the [research map](research-map.md), the [original paper](https://arxiv.org/abs/2302.12950), or the [radius article](../supercritical-radii.md).
For centers at distance $d$, a physical radius $\rho$ becomes $r=2\rho/d$ after
normalization to $-1,1$. The closed, strict and exterior actions use different rim tests.

## Rotation and current status

**Work in Lean first.** Use the project definitions to state, explore,
prove and check the result before explaining it. Review the Lean
artifact first. Keep the handoff to declarations, evidence and gaps.
For a blocked proof record the precise remaining obligation.

**Cycle 29 active.** See the [ledger](agent-ledger.md) for launch order and completed turns.

**One wall and many experiments.** Above the fivefold threshold $R$
the [least length](../proofs/precision-synthesis.md) needed to break
a prescribed infinite orbit into finite components grows quadratically
for large $r$. It is at least $(r-R)/4$ for all $r>R$. A common
upper bound works on countably many orbits. A family of infinite-orbit
seeds of dimension greater than one forces infinite cost. No
finite-length closed wall bounds surviving sizes uniformly. The
[joint experiment](../../scripts/walls/PrecisionSynthesis.lean) can use two
placements in one component. See the [map](research-map.md#cycle-29-results-and-checks)
for implications across the rotation.

**Affine clearance.** At logical dimension $k\ge2$ in a confined dense
disk of radius $R>0$, the sharp upper limit on positive clearance is
$R\sin(\pi/(4k))$. Every smaller positive value works at width $2k$,
and equality fails at every width. [Proof and public checks](../proofs/clearance-lower.md)

**Cycle 29 reviewed checkpoint at `17506d2`.** Independent [frame
and order review](../proofs/referee-report-frame-order.md), 116 library
and 24 downstream named proofs replayed, four scripts checked
against the committed imports, 4,654 tests and 16 animation checks
passed. Only the holonomy branch was published. The free-right
threshold is attained and all finite stages miss it. With the
hidden cyclic output, changing phases restores the disclosed
optima. With increasing output this encoder has sharply lower
optima. The independent reviewer also checked the separate
written proof of nonattainment over arbitrary encoders in the
local research map. Lean covers the polynomial identities. The
reduction from decoder saturation remains to be formalized.

**Cycle 29 reviewed checkpoint at `6e2f5c1`.** The [tap and hidden-clock
bounds](../proofs/referee-report-clock-precision.md) passed independent
review. The kernel replayed 74 library and 42 downstream proofs.
Six scripts passed against the committed public imports, along
with 4,654 tests and 16 animation checks. The claim for open
records at all lengths remains a written proof. The separate
arguments for closed records, meaning all rotations are admissible,
match in order in Lean. Only the holonomy branch was published.
Turns 11, 10, 3, 7, 8 and 2 are covered by these two checkpoints.

**Cycle 29 reviewed checkpoint at `270b790`.** The [adaptive profile,
clearance and stability results](../proofs/referee-report-precision.md)
and [sparse powers](../proofs/referee-report-sparse-power.md) passed
independent review. The kernel replayed 83 library and 49 downstream
proofs. Eight scripts passed against the committed public imports,
along with 4,654 tests and 16 animation checks. Only the holonomy
branch was published. Turns 11, 10, 3 and 7 are complete.

**Cycle 28 closed at `ef12536` on `codex/holonomy`.** Nine completed turns and the [synthesis](../proofs/growth-synthesis.md) passed [independent review](../proofs/referee-report-growth-synthesis.md). The default kernel replayed 354 library and 178 downstream proofs. All 4,654 tests and 16 animation checks passed.

**Cycle 28 reviewed checkpoint at `41a0ee0`.** The
[planar criterion](../proofs/referee-report-censored-sweep.md),
[taps and unknown deletion](../proofs/referee-report-arc-deletion.md),
[three-qubit and unequal-radius bounds](../proofs/referee-report-reference-window.md)
passed independent review and publication on the holonomy branch.
The default kernel replayed 106 library and 47 downstream proofs.
All eight downstream scripts passed against the committed public
imports, as did 4,654 tests and 16 animation checks. The cyclic
hidden-loss comparison is a written calculation. All nine
specialist turns are complete. Synthesis and review continue.

**Cycle 28 reviewed checkpoint at `cb6a446`.** The
[affine geometry and rank](../proofs/referee-report-line-rank.md),
[sample distance](../proofs/referee-report-phase-distance.md) and
[three-shift](../proofs/referee-report-triangle-uniform.md) results
passed independent review, 176 library and 61 downstream root
replays, 11 public script checks on the committed imports, 4,654
self-tests and 16 animation checks. Only the holonomy branch was
published. The four directions in this checkpoint are 3, 7, 10 and
11. This is an intermediate checkpoint.

**Cycle 27 closed at `f14c85e` on `codex/holonomy`.** Nine completed turns and the [synthesis](../proofs/capacity-synthesis.md) passed [independent review](../proofs/referee-report-capacity-synthesis.md). The default kernel replayed 298 library and 171 downstream proofs. All 4,654 tests and 16 animation checks passed.

**Cycle 26 closed at `913ec18` on `codex/holonomy`.** Nine completed turns and the [synthesis](../proofs/switch-synthesis.md) passed [independent review](../proofs/referee-report-switch-synthesis.md). The default kernel replayed 224 library and 152 downstream proofs. All 4,654 tests and 16 animation checks passed.

**Two kinds of stability (7, 10).** For three distinct sites and
arbitrary complex weights the [uniform cubic bound](../proofs/triangle-uniform.md)
is sharp in natural powers. With positions fixed, power two works
uniformly over weights exactly when the two displacements have
[no integer relation](../proofs/triangle-dependent.md). This remains
true for variable strict triangles. Test the fixed sparse integer
mask argument in the research map, then compare four independent
and dependent shifts. For normalized magnitudes $a\ge b\ge c>0$
with $g=b+c-a>0$, see the $O(\sqrt{c/g})$ constant for the
quadratic bound, the skipped progression example, and the matching
written lower bound for the independent-address squared residual.

At [base 512](../proofs/phase-distance.md) only the two complete phase
classes fail among the twelve-subsets. Any mixed ten recover over
$\mathbb Q(\zeta_3)$, with degree cap eight and zero constant term.
The [independent tests](../../scripts/reviews/PhaseDistanceReview.lean) exclude
distances 13 and 14 and exhibit arbitrary coefficient jumps near
every attainable record on one fixed mixed ten-set. Formalize
the written four-row stability criterion and test universal recovery
for nine mixed samples with all six rows incomplete. Compare the
effects of height bounds and short integer relations.

**Width, collinearity and rank observations (3, 11).** The Lean proofs
in [OffLine](../proofs/off-line.md) and [RankQutrit](../proofs/rank-qutrit.md)
and their downstream scripts passed kernel replay and
[independent review](../proofs/referee-report-line-rank.md). For $k\ge2$, every affine register carrying
logical dimension $k$ under known singleton loss needs at least
$4k-2$ sites off any line. A lattice strip attains equality with
$8k$ distinct sites. Every minimum-width placement needs at least
$2k$ labelled rank queries chosen in advance to identify a hidden
term among all binary words. This includes incomplete menus. Upper
bounds require an actual resolving family. Test the matched permutation
and adaptive protocol in the research map. For 1, use `Unlimited.offLine`
for the obstruction on arbitrary subsets. For 2 and 4 compare
physical site deletion with logical qubit deletion. For 9 test the
two parallel lines of the half-turn pair.

**Exact affine capacity.** See the [synthesis](../proofs/capacity-synthesis.md)
and [independent review](../proofs/referee-report-capacity-synthesis.md).
In [the Lean library](../../TDCSG/Tensor/CapacitySynthesis.lean)
`unlimited_iff` equates infinite orbit with unbounded logical
dimension against one disclosed erasure, at the original two radii.
In this model a binary register is supported on the partition words
read by affine lines. Each bit uses four distinct sites, with no
reuse across bits. For $k\ge2$ logical dimensions the exact minimum
on any infinite orbit is $2k$ bits and $8k$ sites, the same as in
the plane. The links may be chosen before the switch order or mask.
Grouping, encoding amplitudes and recovery require additional choices.
At zero at the [finite fivefold switch](../proofs/movable-cut.md) the
maximum is eight logical dimensions. The [paired plate](../proofs/movable-plate.md)
and [independent checks](../proofs/referee-report-movable-cut.md)
distinguish 32 distinct readings from 34 with repetitions.

For a common radius and orders at least two, unbounded dimensions
somewhere are possible exactly for a noncrystallographic least
common multiple at or above the first radius. Changing the seed for
each dimension never improves the threshold. At onset
`first_measure` gives a positive Hausdorff measure bound for
seeds with arbitrarily wide banks at width-dependent **smaller**
radii and unlimited capacity under strict moves at the threshold.
The bound survives deleting any prescribed countable family of circles.
No one smaller radius suffices. Study the approach in word cost,
geometric precision, rate of growth and seed selection.

For $n\ge3$ noncrystallographic, [the half-turn reduction](../../TDCSG/Tensor/CapacitySynthesisMixed.lean)
gives $R_{2,n}=R_{n,2}=2R_{n,n}$. For a half-turn radius $h\ge0$
and other radius $2s$, the group is infinite exactly when the
equal-order group at $s$ is infinite if $4s^2\le h^2+4$.
The forward implication holds at every $h$. The reverse lift uses
the two signs at switches in the overlap. At every positive common
radius some seeds still have finite orbits. Test what survives below
the overlap-cover condition and when one keeps the signs as a
physical label.

At the [unequal fivefold endpoint](../../scripts/reviews/CapacitySynthesisReview.lean),
$h=2\sqrt{2+\varphi}$ and $2s=2\sqrt{3+\varphi}$ for the golden ratio
$\varphi$, the signed lifts of zero attain the minimum width for each
$k\ge2$. The lifts of some open ball in the lens have finite orbits.
With both radii $2s$, the one-dimensional Hausdorff measure of regular
seeds working arbitrarily close from below is at least $1/20$ even
after any given countable collection of circles is removed.

For 4 and 11, one logical qubit encoded in three physical qubits has
optimal worst-site [Bell overlap](../proofs/spin-flip.md) $(2+\sqrt3)/4$
when the lost site is known. The [six-word construction](../proofs/spin-flip-example.md)
attains it at every site. Every optimizer has leakage $1/6$ at each
site in the squared matrix test. Exact recovery on any switch table
requires $m\ge2k$ for all logical dimensions $k\ge2$. The [independent
matrix-unit calculation](../proofs/referee-report-spin-flip.md) gives
the depolarizing channel with multiplier $(1+\sqrt3)/3$ for the
exhibited decoders. The [finite reference result](../proofs/spin-reference.md)
gives all three disclosed optima. See [survivor order](../proofs/hidden-spin.md)
for the one-decoder construction with cyclic output. Test the
strict obstruction for increasing order in the research map.

For 9 and 8, [four disk words](../proofs/cubic-torus.md) at seven above
$1.623576155884372$ realize the torus rotation $(a,a^2)$ on arbitrarily
small tiles at zero for every irrational $a\in(0,1)$ in $\mathbb Q(\zeta_7)$.
The forward marks are dense up to the four edges. On [every infinite
subsequence](../proofs/cubic-torus-rank.md) their jumps have rational
rank three. For $\varphi(n)=6$, nonalgebraicity of the first radius
forces a segment itinerary or a planar exchange above onset at each
infinite critical seed. Test whether the finite word menu can persist
as the enlargement tends to zero. The [seam test](../proofs/referee-report-cubic-torus.md)
finds two legal two-word routes with distinct intermediate endpoints
and the same final point. A subsequence converging to the omitted
corner still has rank three.

For 2 and 8 compare the [mechanical test](../proofs/arc-test.md)
with [intermediate resolution](../proofs/rim-scale.md). On an installed
table of $2m$ distinct rows, strictly positive row weights giving
equal column means after a fixed mask characterize mechanical
sampling with independent phases. Pair reversals alone fail at
twelve rows. On the smooth two-sided rim at common order
$n>0$ with $0<h\le10^{-4}$ the
strict count at $3h/4$ for $m>0$ known times in $c$ runs is
$8^c7^{m-c}$. At $h/8$ it is $2^c9^m$. Test unknown omissions,
the sharp scale endpoints and finite tap budgets. The [independent
tests](../proofs/referee-report-arc-rim.md) separate phase ordering,
prescribed slope and sensitivity to the incoming turn.

For 7 and 10 compare [sharp peak stability](../proofs/triangle-filter.md)
with [exact sample recovery](../proofs/sample-distance.md). For three fixed
magnitudes forming a strict triangle the sharp residual exponent at
unit mass rises from $1/2$ uniformly over placements with two or more
distinct sites to $2/3$ for each mask with independent integer addresses.
At base 512 and degree at most eight over $\mathbb Q(\zeta_3)$ with
zero constant term, the 24 samples have distance twelve. Any thirteen
suffice, and [five unknown replacements](../proofs/referee-report-filter-sample.md)
are correctable in the sense of uniqueness. Six can be ambiguous.
Test the balanced six-plus-six patterns and finite precision.

At width five the [rank measurements](../proofs/rank-gaps.md) separate a
fixed unknown term in four reads on some stable menus and five on
others. A [single menu](../proofs/referee-report-rank-code.md) attains
four while protecting a qubit active at all five bits against each
known singleton erasure. [Every binary switch walk](../proofs/switch-code.md)
supporting logical dimension $k\ge3$ needs at least $2k$ bits.
Test whether equality forces full rank read cost at even widths.

**Switch synthesis.** [Affine cuts and ordered sensors](../proofs/switch-synthesis.md)
both realize each walk of two flips per bit. At the first nonzero
switch from zero, [71 points](../proofs/finite-switch.md) allow 17
groups by count. Every walk fits through width 13 with centered
witnesses and through 16 with [independent offsets](../proofs/movable-cut.md).
At 17, a retracing walk realizes 18 distinct readings and 34 are
impossible. The [same 16 sites](../proofs/switch-plate.md)
can be grouped to allow or obstruct both a qubit and a mechanical
word. The star table is mechanical only through width three. Its
singleton-correcting dimension rises from one to two at seven sites
and stays there. Every protected star qubit has distance two.
[Independent proof](../proofs/referee-report-star.md)

**Reviewed checkpoint at `a375ee6`.** [Two sampling results](../proofs/referee-report-paths.md)
cover rank on every subsequence of marks and the 8 versus 1458
observation count. [Two recovery results](../proofs/referee-report-loss.md)
give the fourth-power Bell rate and linear pair depth. The kernel
replayed 71 library and 30 downstream proofs. The limiting Bell
constant and worst-case trace distance remain written arguments.

**Reviewed checkpoint at `184a986`.** The [sensor checks](../proofs/referee-report-sensors.md)
verify both the switch classification for maximal fivefold tables
and quadratic stability at magnitudes in ratio $1,1,\sqrt2$.
Reordering distinct rows can preclude installation. Coincident
taps can cancel exactly. The kernel replayed 20 library and
28 downstream proofs, including the independent tests.

**Reviewed checkpoint at `28c1378`.** [Three loss tests](../proofs/referee-report-menus.md)
cover optimal encoders at even width, one term against all affine cuts
and whole-row recovery. At five sites `odd_slack` breaks the alternating
pattern. With known deletions and two replacement budgets, the sum
of all three budgets must be strictly below the row distance for
universal agreement on chain totals. The kernel replayed 54 library
and 35 downstream proofs, including the independent checks.

**Cycle 25 closed at `79f04db` on `codex/holonomy`.** Nine completed turns and the [synthesis](../proofs/cut-synthesis.md) passed [independent review](../proofs/referee-report-cut-synthesis.md). The default kernel replayed 177 library and 123 downstream proofs. All 4,654 tests and 16 animation checks passed.

**Reviewed findings.** See [three recovery bounds](../proofs/referee-report-dimensions.md)
at `32a8dad`. The common table encodes at most $\lfloor m/2\rfloor$
logical states at $m\ge2$ with exact correction of each singleton loss,
and this is attained. Ordered prefix ranks separate all term words.
Mahler residues determine positive chain totals up to the sharp
coefficient-field bound under the stated stride conditions.

The [scale checks](../proofs/referee-report-scales.md) at `46c4cff`
give sharp growth orders. The internal crop radius for the common
half-block table grows linearly with the number of sites, and a
quadratic power suffices for equal-modulus three-tap cancellation
at distinct locations. A signed second difference defeats the
same power for unequal magnitudes.

The [itinerary checks](../proofs/referee-report-itineraries.md) at `8dd8f85`
give $\log 9$ per full logistic word on the compact two-sided layer
and on its reflection for negative rotation. At seven an infinite
orbit and a short legal cycle share a starting point. The directed
certificate is sufficient for algebraicity if present at onset.

The [record checks](../proofs/referee-report-records.md) at `24518ba`
connect one fixed fivefold trajectory with sharp inverse-square
leakage for consecutive records, and verify pairwise identification
through closed disk tests for all equal orders at $r\ge1$ in the
midpoint orbit. Supplied arrival budgets and logical bases matter.

**Cycle 24 closed at `e0f5f50` on `codex/holonomy`.** Nine completed turns and the [synthesis](../proofs/pattern-synthesis.md) passed [independent review](../proofs/referee-report-pattern-synthesis.md). The default kernel replayed 179 library and 86 downstream proofs. All 4,654 tests and 16 animation checks passed. The [project-wide review](../mathematics-review.md) sets the baseline for the nine active tracks. [Step 0](../proofs/tiling-foundation.md) passed [independent review](../proofs/referee-report-tiling-foundation.md) at `5efbfae` outside the rotation.

**Current results.** [One table in three experiments](../proofs/pattern-synthesis.md)
connects an irrational fivefold path, a periodic control depending
on size and a common surviving list of registered sensors. For $m$
sites the sharp count is $2m$ rows. A periodic mechanical control
with equally spaced taps needs period at least $2m+1$ for $m\ge2$.
See [one path](../proofs/sample-plate.md) for the special four-site
code. Its first 33 consecutive bits agree with the period-13
control. The code requires external coherent preparation. Any
contiguous factor code of dimension at least two suffers
[quantitative loss](../proofs/factor-quantitative.md) at some site.

For the other tracks use [Mahler phases](../proofs/mahler-phase.md),
[simultaneous cuts](../proofs/crossing-power.md),
[dominant masks](../proofs/equal-walk.md),
[switching](../proofs/switch-growth.md),
[interval certificates](../proofs/interval-trap.md) and the
[price of resolving an edge](../proofs/priced-edge.md). The sevenfold
example excludes a specific scale. The actual onset is open.

**Shared tiling library.** Use `import TDCSG.Tiling`. A motion may
break closedness at a single corner. Uniform tests suffice for rigid
transport. For the marked qubit compare `Readout.recover` with
`Readout.Marks.traceMarks_ket` on the same encoder. Recheck these
[examples](../../scripts/reviews/TilingReview.lean) on representation changes.

**Common resources.** The [single chart](../proofs/one-chart-code.md)
supplies the selected Shor support. The eight rows need a prescribed
order and external coherent amplitudes. See [three taps](../proofs/three-translation-bound.md)
for the sharp dominant exponent, [simultaneous steering](../proofs/smoothing-shared-cost.md)
for a worst-case cost and [mixed words](../proofs/critical-mixed-chord.md)
for the conditional algebraicity theorem at the first radius.

**What finite readings recover.** On the fivefold orbit of zero at
the first radius and at four, [returning words](../../TDCSG/Walls/TranscriptTopology.lean)
give a finite certificate at every member of a set exactly when it is
relatively open. In the full union the critical [blind ball](../../scripts/walls/RegistrationSynthesis.lean)
shows why hypotheses on the site matter. At $5/2$ an adaptive finite
test also accepts [unused competitors](../proofs/walls-edge-transcripts.md)
for a genuine placed edge.

**Which copies require noncrystallographic orders?** The [physical
support test](../proofs/physical-support.md) at fixed $r\ge680$ realizes
the eight nine-site rows for all $m,n\ge3$. One list of shifts works
at every copy count precisely for noncrystallographic common order.
Any positive minimum spacing bounds the number of copies. Compare
word depth, spatial resolution and connected loss at fixed code distance.

**When active.** The [routing guide](research-agents.md) and
[ledger](agent-ledger.md) preserve the direction numbers.
Give 1–4 and 7–11 one substantive turn each. Consult 5 on specified
observable algebras under 3/4 and 6 on spin, fermionic information or
dynamics under 4/8. Neither has a scheduled turn. Count launches and
completions separately. Among unserved active tracks use lifetime
research launches, then numeric ID. After nine turns, synthesize,
independently review and check in. Honor any stopping cycle before
preparing another.

**Tiling codes.** [Direction 11](research-map.md#11-tiling-codes-and-rotation-orders)
owns code families derived from tilings, geometry of erasures, rotation
orders and bounded defects. Track 4 owns channels, general decoders and
capacity. Compare a fixed action carrying different tilings and a fixed
tiling carried by different actions. Track which labels and addresses
must be supplied. Equal thresholds for [grid and Penrose transport](../proofs/walls-portal-penrose.md)
do not establish equal recovery.

[Finite support](../../TDCSG/Tiling/Shatter.lean) bounds exact distance by
the VC dimension for binary codes and by the Daniely–Shalev-Shwartz
dimension for any finite alphabet. See `IsCode.recoverable_iff` for the
full erasure criterion. The [independent checks](../proofs/referee-report-support-menu.md)
include an opposite pair that passes every diagonal test. The
[pattern bound](../proofs/two-disk-patterns.md) gives distance at most
seven on registered fivefold chart rows at one radius at or above the
necklace threshold. Test sharpness under matched resources.

**What earns a turn.** Use explicit selection rules and incompatible
controls in 1, geometry beyond frequencies in 2, and simultaneous cut
bounds or counterexamples in 3. In 7 prioritize [harmonic analysis and
sparse recovery](../review/inversion.md), in 8 quantitative simultaneous
control, in 9 mechanisms for algebraicity and in 10 analytic transport
and stable arithmetic sampling. Set aside fitted clocks, uncalibrated
matches and isolated decimal refinements without a structural test.
The [review](../mathematics-review.md) explains these choices.

The [correlation synthesis](../proofs/correlation-synthesis.md) and its
[independent review](../proofs/referee-report-correlation-synthesis.md)
cover 251 public results, 168 script theorems and both plates.
See the [results](research-map.md#cycle-22-results-and-checks)
and [ledger](agent-ledger.md). The project-wide review is separate
from specialist turns. Preserve the unfinished height and contact
material as read-only background in its own appendix.

**Arithmetic dimension and control.** A [rational matrix](../proofs/physics-exponential-gram.md)
of exponential correlations with common denominator and scale bounded
as in `ExponentialGram.card_le` has at most 56 times the bit budget
in distinct sites. The rectangular version proves real irrationality
for a three-by-two grid from two rationally independent lists. Use
the recurrence for the differences of squared distances at successive
turns. [Eight observations](../proofs/smoothing-sigmoid-access.md) after
entry into an open set force irrational access. With two squared-radius
logistic turns of order at least two, either sign and any nonzero
widths, one forward word can approximate every prescribed finite list
of outputs from distinct inputs. Plane area prevents any sequence from
collapsing a positive-area set to one value. The proof gives no entry
length bound. Compare the [phase fibre](../proofs/physics-phase-fibre.md)
of a finite register with full symmetric positions, where exact
attainability still has scalar constraints.

**What one extra query buys.** For finite distinct radii above the first
fivefold threshold, in the direct sum of area spaces the [separated
capacity](../proofs/physics-sector-bound.md) of the single-site problem
equals the number of sectors. [Two sites](../proofs/physics-lens-projector.md)
recover all integrable complex densities up to null sets. Every isometric
qubit has two orthogonal inputs with equal-prior conditional confidence
of supremum one. The joint hit can be arbitrarily rare across encodings.
A different basis can stay hidden. Keep this separate from geometric
deletion and from the statistics of a classical orbit.

**Precision in three measurements.** For a [registered surviving crop](../proofs/walls-chart-margin.md),
the joint radius and endpoint error is at most C/N on compact
above-critical ranges under one-sided approximate inclusion with a
common translation. In the [finite mask problem](../proofs/walls-mask-power.md)
the power on the peak coefficient can be 2^(m−1) for m taps. No natural
power below m suffices in general. For [mixed words](../proofs/critical-word-margin.md)
the conjugate bound gives a deterministic margin against changes in both
radii and the seed. At seven at B and zero the guaranteed margin is
inverse fourth power in depth. These three estimates have different
quantifiers. [Mahler residues](../proofs/holonomy-mahler-poles.md) detect
transcendence and rational rank by a finite block under the stated
hypotheses, yet no absolute precision for a fixed finite set of samples
works over all degrees.

**What a fivefold observer can recover.** In the
[inverse synthesis](../proofs/inverse-synthesis.md), even the first
infinite orbit determines its common radius from a fixed physical
width or from all squared distances in one internal chart. A finite
nonempty internal crop of radius $N\ge1$ gives an error bound $C/N$
with a calibrated ruler. The [review controls](../../scripts/reviews/StarInverseReview.lean)
show that compatible observations within the squared-distance noise
limit identify the exact set of squared distances in the crop.
Even knowing all directed differences can miss a unique triangle.
All five finite crops can be unchanged when a radius moves to one
where the triangle repeats. See the [exact diagrams](../proofs/inverse-plates.md).

The [transfer tests](research-map.md#transfer-tests-after-the-fivefold-inverse)
connect the orbit, the observed information and its cost.
The [spectral proof](../proofs/walls-mask-spectrum.md) separates all
summable mixtures of distinct translated charts by single-site
occupation readings. The [area model](../proofs/physics-diffuse-window.md)
hides an entire subspace from the same tests. A [single chart](../proofs/walls-orbit-row.md)
and [summable mixtures](../proofs/referee-report-arc-rows.md) remain
identifiable after erasing a half-plane. Compare the price of
fixed and adaptive sites in the [six-translation theorem](../proofs/walls-adaptive-readout.md).
Parity costs three fixed sites or two adaptive queries. The
[finite quantum measurement](../proofs/physics-observation-menu.md)
allows one input isometry per measurement. Each site is private,
while the joint outcome can realize noncommuting effects. For
a fixed code of the product size, [a pair shares an input
isometry](../../scripts/reviews/WindowReadoutReview.lean) exactly when
the measurements are jointly measurable.
With the [area decoder](../proofs/physics-site-decoder.md), copying any
specified site allows exact recovery. In the countable atomic model
there is always a site that defeats a qubit. At four a
[single ordered pair](../proofs/walls-star-exceptional-orbit.md) identifies
the unique exceptional orbit. At every larger radius the same pair
[recurs with bounded gaps](../proofs/referee-report-exceptional-orbit.md).
For the [swapped area code](../proofs/physics-two-sites.md), the pair at
internal sites zero and five has unconditional joint probability
zero on one basis state and at least $1/328$ on the other, at radii
four and five. Neither individual site reveals the state.
The [two plates](../proofs/window-plates.md) compare a deterministic
decision tree with a conclusive event that can fail to occur.

**Arithmetic dimension and returns.** One [sevenfold experiment](../../scripts/continuation/WindowScaleSum.lean)
uses normalized return distances sampled at levels $5\cdot7^j$
to produce a transcendental sum. The level selection is external.
Keep the [chain test](../proofs/holonomy-mahler-chain.md)
for a **series value** at algebraic input distinct from algebraicity of
critical radii. At order seven, look for a nonidentity limiting rotation
at every enlargement or for a [uniform scale](../proofs/critical-sturmian-scale.md).
The first would force the same placement infimum for every eligible
field slope. The second would give algebraicity. Neither condition
has been established there. At the explicit upper bound
$B=1.623576155884372$, [scaling](../../TDCSG/CriticalRadius/RotationCentresSeven.lean)
gives infinitely many legal centres. The [return test](../proofs/critical-rotation-centres.md)
at zero gives two exact spin phases and fourteen limiting ones at
every radius at least $B$. At $s>B$, each eligible slope has
all-phase tracks at zero on arbitrarily small spatial scales. A [finite prefix
test](../../scripts/critical-radius/RotationCentres.lean) can be fooled. Knowing
[both executing words](../../scripts/reviews/RotationCentresReview.lean)
determines the irrational slope.

**Three tests for germ transport.** For strict motions at seven,
$s\ge B$, every germ at zero is path independent. Only series in
$z^7$ have continuous transported Taylor coefficients at zero.
Only constants admit one analytic representative near zero.
See [the classification](../../TDCSG/Continuation/ReturnGermLimitSeven.lean)
and the [endpoint proof](../../scripts/continuation/StrictReturnEndpoint.lean).
From an integral seed every word has algebraic-integer cost.
Each positive tolerance permits all fourteen spin phases at
nonzero endpoints already at some $t<B$. The margin may shrink.
This is inverse affine transport along disk words.
For $s>B$ the [finite Taylor test](../../scripts/walls/WindowSynthesis.lean) shows
that every fixed coefficient cutoff misses the distinction even
when the observer sees all strict endpoints. At five, [aligning
indexed charts](../../TDCSG/Continuation/ReturnGermLimitFive.lean)
can decide whether a particular rotation is realizable. Keep the
motion radius strictly above both seed thresholds, and apply
any common erasure after alignment.

In smooth dynamics the
[joint density theorem](../proofs/smoothing-sigmoid-sweep.md) assumes
irrational access from every point. In discrete dynamics the
[spin criterion](../proofs/physics-spin-symmetric.md) assumes the full
position group. Test the hypotheses before transferring conclusions.


**Information near a threshold.** In the [resolution synthesis](../proofs/resolution-synthesis.md),
opposite golden tests allow ties arbitrarily near the first one at
equal counts only for count one, even with equal field degrees.
Every infinite fivefold orbit above the first radius carries both
Penrose crops at all but finitely many anchors. The [ten directions](../../scripts/reviews/LensReview.lean)
work at every scale at the fixed-disk price. The two-sector
adjustment gives a strict upper bound at positive marker overlap
when both routes occur. Compare information from one observation,
the price of uniformity and any missing labels in each test.

**What survives equal degrees and equal costs.** Read the
[separation synthesis](../proofs/separation-synthesis.md). Equal
cyclotomic degrees and equal turn-residue counts leave the golden
test ambiguous at exceptional weights. Uniform fivefold access leaves
adjacency ambiguous even with exact endpoint prices. A nonzero flag
overlap fixes the exact one-use dimension despite a quadratic decrease
in approximate error near zero overlap. State the numerical bounds,
quantifiers and the decoder's observations before comparing the three.


**What a disk record determines.** The [synthesis](../proofs/opening-synthesis.md)
uses the zero set of the recovered character to identify exactly which
functions of its level survive. They are the functions of prime support.
At the lcm of the disk orders read index five for the golden two-contact
criterion and index two for hinge permutations. For the parity of
relative masks, read index two at the gcd level. These levels are
chosen externally. The principal characters of levels 5 and 25 have
identical rows but different cyclotomic field degrees.

[Exceptional readings](../proofs/holonomy-exceptional-reading.md) give
fewer than $N+M$ ties for every inequivalent pair, all algebraic
irrational. A single transcendental weight suffices too. Allowing
levels to vary gives arbitrarily many ties in any interval $(a,1)$,
even while preserving the divisibility tests through any finite cutoff
of two specified positive base levels. These statements choose the levels and weights
together. Levels 105 and 22 have [exactly two crossings](../../scripts/reviews/PrimeReadingsReview.lean).
In the [synthesis](../proofs/separation-synthesis.md), orders $(15,7)$
and $(2,11)$ have residue count one and disagree on golden contact
despite both ties. A rational weight determines exactly which primes
can occur in the count. At fixed level the possible counts are all
positive divisors of the equal-order count. For the exceptional
weights the [degree constraint](../proofs/holonomy-degree-balance.md)
can include equality or any positive rational ratio. The concrete
equal-degree comparison uses levels 105 and 104, degree 48 and one
residue on each side. For degrees bounded by $D$, the
[Lean bound](../../scripts/reviews/DegreeBoundReview.lean) gives fewer than
$4D^2$ ties for every inequivalent pair of character rows.

At the [sharp infimum](../proofs/holonomy-principal-floor.md)
$0.758651<t<0.758652$, every principal reading still determines
prime support. At any smaller positive weight it does too.
Different rows can tie arbitrarily close above $t$. The
[sharp minimum](../proofs/continuation-price-floor.md) below $0.758652$
uses the odd primes through 47. An [ordered family of disk experiments](../../TDCSG/Continuation/Resolution.lean)
with opposite golden tests can approach $t$ at any fixed positive
rational degree ratio exactly for an odd first residue count and
a power of two for the second. [Prime replacement](../proofs/referee-report-resolution.md)
gives a tie no later through $19/25$. Prove both cost comparisons
uniformly and quantify their dependence on the gap. The external Mahler theorem would
give transcendence. The sharpness proof itself is unconditional.


The [drift comparison](../../scripts/continuation/OpeningSynthesis.lean) fixes three
substitutions and one deletion per candidate. In the tested drift range
the order 3/6 smooth pair agrees with the entire cutoff-eight hard bank
at every positive duration exactly on $(-8/225,-24/875]$. Both then
require 38 scheduled ticks. The cutoff-nine hard bank always differs
from the smooth pair at 40 scheduled ticks.

**Which data reveal the order?** The [comparison](../proofs/observation-synthesis.md)
uses two experiments. At fixed odd period, a permutation conceals a
rotation order in the [unordered hits](../figures/physics/registered-period.svg).
In a [fivefold code](../figures/physics/paired-loss.svg), permuting the
survivors on one hidden route lowers the exact maximum dimension by
one. The [independent crop check](../proofs/referee-report-annuli-paired.md)
gives ranks 18 and 18 on the 27-row core before reversal and
nine and nine there after reversal. The order of a record and the
receiver's knowledge of the permutation both matter.
A [single swap](../proofs/physics-single-swap.md) on the hidden minus
route suffices for this change on the 27-row core. The two erased
tables stay fixed. The larger 1,069-row crop uses an executable label
comparison, with approximate bounds given by written arguments.
[The exact formula](../proofs/physics-orbit-attainment.md) holds for
aligned reflection with one injective receiver packing and two
nonzero route amplitudes. Every nonorthogonal pair of pure route
markers gives the same maximum. Lean proves a jump on two rows and
[the jump to ten on 27 rows](../../scripts/reviews/OrbitFlagsReview.lean) with
basis markers. The general orthonormal case is a written argument.
At dimension ten [the Lean bounds](../proofs/physics-marker-rate.md)
on optimal entanglement infidelity are $p_*h^2/14400$ and $9p_*h^2/50$
for isometric encoders and joint decoders. The explicit encoder
costs exactly $9q/50$ with a marker guess of error $q$. With the
same decoder [one amplitude change](../proofs/physics-marker-tilt.md)
attains $9(1-\sqrt{1-2q+2q^2})/50$ and a second gives strictly less
for $0<q<1$. Compare with the joint optimum at fixed encoding.
[Worst-case trace distance with a reference](../proofs/referee-report-cost-flags.md#error-at-dimension-ten)
still has written bounds.

**Torsion costs (§3).** The [addition chain proof](../proofs/physics-doubling-tensor.md)
counts elements killed by m in a finite group via 6k−2 entries for
a k-step star chain ending at m+1. Closure identifies the final
value with 1. Binary chains give logarithmic overhead. At seven
[the graph proof](../proofs/physics-torsion-graph.md) gives a sharp
16 factors even with one positively weighted rational mixture.
By [signed factorization](../proofs/physics-torsion-signed.md) the minimum
is 17 when all three weights are nonzero but their sum vanishes. One
[fixed repeated edge](../proofs/physics-fixed-edge.md) works. In fact
every edge works when the sum vanishes. Six column edges work for
all mixtures with three nonzero weights. The [base, column and
joint gaps](../proofs/physics-mixture-recovery.md) together recover those
weights up to permutation. At zero total [every graph gap through
degree 17](../proofs/physics-single-repeat.md) reads a multiple of
$K=(abc)^5(a^2+b^2+c^2)$. A collision of different unordered
rational triples at nonzero $K$ would require 18 entries. At
$K=-192$ the [two primitive systems](../proofs/physics-repeat-fibre.md)
are excluded by the written application of Darmon and Merel. The Lean
implication still assumes both exponent-17 inputs. Seek direct proofs
using the norm constraints, and test other nonzero levels for collisions.
The [anonymous query experiment](../proofs/physics-anonymous-graph.md)
distinguishes the same two tables in law at 16 queries.
Omitting a colour makes the matrices equivalent up to a permutation
for every pair of groups of the same order. At 11 try 18 through
21 entries. For abelian groups of fixed size, ask how far the list of
prime-power counts can be truncated before it loses a primary factor.

**Transport tests (§§1, 7, 9).** [Sturmian interchanges](../proofs/critical-sturmian.md)
exclude raw irrational mechanical centre sequences at every finite
radius with both orders above one. A fivefold return label can still
encode several active letters. If a lower mechanical sequence uses two
fixed valid words and its endpoints have infinite range, both words
act by translation and the slope belongs to the order's cyclotomic
field. For a common order n>1, the [converse](../proofs/transport-synthesis.md#which-slopes-occur)
gives a single pair working at every phase for sufficiently large radii.
The golden record is possible precisely when five divides n. At fixed
radius a given pair needs only its two branch endpoint tests per word
once the segment is placed. The [minimum placement proof](../proofs/critical-sturmian-placement.md)
uses a smallest enclosing disk. At mixed orders m,n>1 the field
test uses lcm(m,n) and zero signed totals suffice. At a common order
the attained algebraic minimum extends to a finite menu or bounded
word length whenever one pair works. No finite cap realizes all
fivefold field slopes. Arbitrarily costly spellings can induce the
same translations. At most [two consecutive returns](../proofs/critical-sturmian-strict.md)
can require a rim. The [sharpness construction](../proofs/critical-sturmian-two-rims.md)
attains both with fixed translations and fixed mixed signed turn totals
at an arbitrarily high minimum. Rephasing gives a strict infinite orbit at a
closed minimum, without a common positive margin on any tail.
For feasible families closed under [shortening](../proofs/critical-spelling-reduction.md),
attainment is equivalent to uniformly bounded conjugates of intermediate
offsets along arbitrarily good paths. The exact factor in the bound
on blocks per distinct frame is $\gcd(m,n)/\Phi_{\mathrm{lcm}(m,n)}(1)$.
The unrestricted infimum, the first infinite orbit and the threshold
for all points are distinct questions. For [quartic orders](../proofs/critical-quartic-tracks.md)
the first two coincide at every irrational field slope in $(0,1)$.
QuarticTracks.above gives two translations for all phases about
any infinite seed with arbitrarily small radius increase. At seven
test a uniform rank of at least five or a full real cubic line in
each rational span of small shifts, then test the separate bound
on prefix offsets needed for attainment.

**Storage and observation (§§4, 5, 6, 7).** [Spectral tails](../proofs/physics-memory-tail.md)
measure the part of a target marginal inaccessible at the rank supplied
by the surviving words. On the [nine-row reflection cell](../proofs/physics-reflection-cost.md)
the exact minimum error in unhalved trace norm is
4√(p(1−p)) max(0,K−5)/K. Encoders on the entire crop remain open.
For [one encoder and two cuts](../proofs/physics-joint-tail.md) the common
survivor has dimension c. The unhalved reference errors sum to at least
3−√(1+8c/K), independent of both erased dimensions. Separate targets
can each be achieved exactly while the best common error is positive.
For a qutrit in three qubits the [purity argument](../proofs/physics-qutrit-gap.md)
gives $(\sqrt{401}-3)/21>0.81$ in Lean. With one perfect erasure test
the [sharp minimum](../../TDCSG/Physics/QutritPerfect.lean) for the other
is $(1+\sqrt5)/3$. The joint minimum remains open. For a nonempty
proper right arc, [seven blocks](../proofs/physics-thick-clock.md) suffice
for an ordered pair on the unit clock. The [spin signs](../proofs/physics-parked-spin.md)
also include parked labels on a strict register. Check the boundary
convention, and test which pair transports survive uncertain registration.

**Finite freedom (§§1, 4, 6, 7, 9).** [Spin matching](../proofs/physics-spin-wrap.md)
and [cost](../proofs/physics-finite-freedom.md) distinguish changing the
assignment for each finite list from fixed generators. For admissible
even pairs at fixed radius at least 128 each finite list can be separated
at a single seed with frame preservation. For positive radius and
common order P at least three, one probe at B blocks gives at most
O(B^(φ(P)−2)) outcomes. Fixed finite probes eventually fail even with
full spin fibres. A free subgroup remains a separate question. Seek
matching upper costs on two common substituted words and thresholds
for permutation control, preserving the distinction between recorded
endpoints and intermediate paths. For [two cycles with one common
site](../proofs/physics-hinge-position.md) the position group is alternating
if both orders are odd and symmetric otherwise. Relative sign masks are
unrestricted if either order is odd, even otherwise. They
[exhaust the lifts](../proofs/physics-hinge-frames.md). At two joints
the same site permutation can even have different squared phases.
On [two adjacent squares](../proofs/smoothing-square-extension.md)
the 120 permutations have 1,024 lifts each. Of those over the
three exchanges in $BABAA$, 256 have order four and 768 have
order eight. No choice of full lifts respects products. Retaining
only the squared phases permits [such a choice](../../scripts/smoothing/SquareExtension.lean).
Test when a tree of cycles admits compatible full lifts.
The [shared square
swap](../proofs/physics-shared-clock-spin.md) at two registered angles
realizes all 32 even masks at ten signed blocks. The [cost census](../../TDCSG/Physics/LiftCostCensus.lean)
proves that exactly 24 of 120 permutations admit all lifts at the
positional minimum. Flipping just the two parking sites over the
identity costs twelve blocks or fourteen individual turns.
The [inactive pairs](../../TDCSG/Physics/LiftCostGraph.lean) give a
binary coloring test for the lifts attainable by full-turn edits.
On [seven sites](../proofs/physics-lift-span.md) the three shortest
routes for $(0\,5\,6)$ are all necessary. One, two and three
routes yield 32, 48 and 64 signs at seven blocks. At the shortest
letter length eight only three masks remain. Test larger families
via the linear constraints imposed by the active sets.

**Finite lower bounds (§§1, 2, 9).** A finite set blocking all cheaper
words exists at positive cost exactly when the strict orbit on the
chosen side is finite and misses the other endpoint. At the first
fivefold critical radius, [two boundary points](../../TDCSG/Walls/FiniteCut.lean)
admit a sharp word but require arbitrarily large finite sets as the
lower bound approaches that radius. At the necklace eight sites always
suffice and sometimes are necessary. For the moving pin the number
is forty. At five, [global exactness](../../TDCSG/Walls/CutDescentBounds.lean)
holds for every represented pair. For $r>F$ every infinite orbit
approaches zero at $r$ itself. Choosing $F<t$ gives one finite
test for $T(x)\le r$ throughout $r\ge t$. For $r>F$ the strict
orbit is infinite iff $T(x)<r$. For algebraic seeds and at local
maxima, $T(x)$ is algebraic. All positive prices except $F$ have
a [finite certificate budget](../../TDCSG/Walls/CutDescentAttainment.lean).
At $r>F$, [all infinite orbits](../../TDCSG/Walls/CutDescentLimits.lean)
have the common accumulation set $\overline{\{T<r\}}$, also the
accumulation set of $\{T\le r\}$. Their closures equal this whole
sublevel outside a finite exceptional set per cutoff. Test whether
any isolated seed occurs, bound the budget near $F$ and resolve
affine attainment at $F$. At ten the [axial pair](../proofs/walls-cut-descent-ten.md)
needs 52 sites at $U_{10}$ and has no finite reverse certificate.
Determine whether 52 suffice by combining the sector triangles
with strict transport along the two conjugate tenfold chords.

**What appears at first entry (§§1, 2, 4).** [Full transport](../proofs/walls-penrose-transport.md)
holds precisely for infinite fivefold orbits at $r>F$. A given
anchor must be reachable with $T(a)<r$. At first entry above $F$
all corners have the same price. At $F$ test vertices alone.
For each golden scale, [all cyclotomic translations](../proofs/walls-midpoint-lens.md)
on their lenses in the disk of radius $\rho>0$ about $a$ have
minimum common radius $T(a)+\rho$. A prescribed affine map
between two critical centres works on its lens at $F+\rho$
unless the centres align and the map fails at $F$ itself.
From every seed in the fivefold pin neighbourhood, all corners of either bounded
[Penrose crop](../../TDCSG/Walls/GoldenDescentPenrose.lean) join at
the very same seed threshold at every sufficiently deep scale.
[One word per directed displacement](../../TDCSG/Continuation/SeparationSynthesisPin.lean)
works at $12/5$ across the perturbation ball after entry. The forward
barrier gives the same lower bound even on unreachable targets of
norm at most $1/16$. Reachability is exactly membership in the
unrestricted orbit of the anchor there. Compare edge and nonedge
pairs of the same displacement at minimum cost, including their spin.

**Boundary and fivefold comparison (§§1, 2, 8).** One [unlocated
loss](../proofs/walls-deleted-pulse.md) changes the clock. Without
substitutions, [three directed edges](../proofs/walls-three-edges.md)
give exact scheduled length $3K-\lfloor K/3\rfloor-1$ for $K\ge6$. At cutoff
eight and three substitutions the exact nominal length is 38.
From four substitutions onward [the four coupled suffix costs](../proofs/walls-deleted-threshold.md)
give 8t+13 scheduled ticks and 8t+12 received bits. The same law
persists from budgets five and seven at cutoffs nine and ten.
Test whether another pair can dominate at larger cutoffs.
In the calibrated smooth 3/6 pair the [long-phase adjustment](../proofs/smoothing-drift-window.md)
preserves the signed cutoff through the old endpoint. At the new
breakdown values with three substitutions the first sufficient
lengths are 30 and 29. With [one loss](../proofs/smoothing-detuned-loss.md)
these become 37 and 34 nominal ticks. The [full drift theorem](../proofs/smoothing-drift-bands.md)
classifies every drift in $[-1/10,1/10]$. The nominal length takes
eight values on ten intervals including the singleton zero. Around
zero the lengths are 40, 37 and 39. The two sets of words at length
40 distinguish 13 classes. Their [sets of 39-bit survivors](../proofs/smoothing-drift-survivors.md)
give exactly the same classification after a single unknown deletion.
In fact [nineteen losses](../../TDCSG/Smoothing/DriftTwo.lean) still preserve
every class. At twenty the [same two languages](../../TDCSG/Smoothing/DriftTwoSharp.lean)
occur at drifts $-1/10$ and $-88/975$. Nine subsequence tests suffice
for the positive result.
The [first merger](../../scripts/smoothing/DriftFirstMerge.lean) occurs at five ticks.
Compare losses at other window lengths and test the role of a phase
shared by both clocks.
[RegisteredPeriod](../../TDCSG/Smoothing/RegisteredPeriod.lean)
proves that the two systems have the same least period at each
nonzero test drift. If their initial angles match, a permutation
identifies the full periods. [Examples](../../scripts/smoothing/RegisteredPeriod.lean)
show how independent angles and even denominators can break the
match. Ordering still separates the signals. The finite certificate covers
all real phases at each calibrated rational rate. For whole drift
intervals compare the cyclic orders of all rising and falling edges.
In [nine first-arrival bands](../proofs/walls-marker-annuli.md), the two
extra ports reduced conflicts from 113 to two but increased unmatched
sites from 4,751 to 5,669. All 7,130 new sites tested negative.
One of the 114 missing vertices has a [sharp opening](../proofs/walls-pin-germ.md)
at squared radius 14753−9114φ. The moving seed has a 40-point strict
orbit and an infinite closed orbit at its threshold, with one contact
throughout a ball of radius 1/1000. That radius is sharp for the whole
[312-vertex list](../proofs/walls-target-tree.md) from zero. The tree
uses 1,694 signed turns. Each link needs at most 12. Exact enumeration
of the crop is executable. On the [543 short displacements](../../scripts/walls/TargetEdges.lean)
the shared-word test separates all-active words from the piecewise
action. Three demands have respective pairwise costs 45, 45 and 46
but the triple needs 183 with all turns active and 52 allowing idles.
The positive replays are kernel-checked. The minima come from search.
In [a different triple](../proofs/walls-active-trap.md) every pair has
a common fully active spelling of at most 51 turns, and no such spelling
works for all three at any length. A 62-turn word succeeds by selecting
different sites at some turns. The joint active component has 21 states.
The entire separation holds from the shared radius up to but excluding
5/2.
The depth-93 bare crop
gives dimensions ten and nine under the two packings by exact checks
and written arguments. The [general rank proof](../../TDCSG/Physics/PairedLoss.lean)
allows arbitrary encoder branches and nonzero route amplitudes. The
[decoder construction](../../TDCSG/Physics/PairedLossRecovery.lean)
extends balanced supports to the full register. The finite
hypotheses on this orbit are tested by executable checks.
On the [fivefold held-out crops](../proofs/walls-marker-holdout.md)
an increase of one in the retention budget can add a label, even
as total conflicts fall. IndexedPulse.possible_iff
counts disagreements outside the union of two masks for arbitrary
substitutions. GoldenAdditions.decoder_iff uses the maximum of two
directed deficits under compatible colours. Seek a common criterion
for immutable colours, directed additions, masked indices and bounded
substitutions via finite per-port cost sets. Compare the free choice
of corrections to actual phase perturbations, which couple ticks.

**Critical word complexity test (§§1, 7, 9).** For an injective active
frame ray at the first radius F, cover its physical sites by one set
per length k+1 centre word. ActiveTriple.site_bound gives diameter at
most 2 sqrt(F² − threshold(k)²). Compare the covering number of the
site closure at that scale with the number of observed words. Repeated
blocks with equal initial slopes force a nonzero translation bounded
by this diameter. Combine the cyclotomic lower gap at the return time
with substitution recurrences. Distinguish a count of possible words
from the entropy of any fixed orbit or invariant measure.

**Collective memory.** [Surplus memory](../proofs/physics-surplus-memory.md)
uses joint matching on finite probes in one local correction class.
[Channel review](../proofs/referee-report-surplus-channel.md) checks the
written sharp exponent c at m=2e+c, fixed c>0, fixed phase order and
fixed positive tolerance below half. Lean covers finite ingredients.
The full concentration, decoder and asymptotic statements remain written.
An isometric encoder is necessary for the stated auxiliary rank test.
Test preserving coherence across different survivor alphabets to narrow
the logarithmic gap. Arbitrary phases and zero error remain separate.

**Current evidence.** [FullTrace](../proofs/holonomy-full-trace.md)
recovers the sequence of any Dirichlet character up to global
conjugation from one real geometric reading at any rational weight
strictly between zero and one. The positive levels can differ. See
the [odd-order tests](../proofs/holonomy-odd-trace.md) and
[twelfth-root carries](../proofs/holonomy-twelfth-carry.md).
[Precision](../proofs/holonomy-reading-precision.md) gives exact midpoint
gap 1/(2^p−1) relative to level one, where p is the largest prime
under the cap. Other pairs can be closer, already at cap four.
[Norm separation](../proofs/holonomy-reading-norm.md) gives H⁻ᵈ for
inequivalent rows, using the degree of the difference and lcm H of
the period denominators. Classify exceptional irrational weights
and test uniform estimates on general rational grids. Distinguish
this observable from a Dirichlet L-value. [Loss circulation](../proofs/physics-loss-circulation.md)
compares hidden and supplied loss routes. The seven bare dimensions run
from 9 to 509. The 28 crop computations use executable certificates.
Marker announcements change the input alphabets in the later crops.
The [overlap comparison](../proofs/referee-report-route-overlap.md)
establishes different capacities with equal output counts within one
cell. [Capped matching](../proofs/referee-report-memory-budget.md) limits
the independent target experiment and tests coherent hidden swaps.

**Fivefold transfer.** The [transfer experiment](../proofs/walls-golden-transfer.md),
[plate 18](../figures/walls/18-golden-transfer.svg) and
[review](../proofs/referee-report-golden-transfer.md) fix a 69-port
rule on one signed zero-seed orbit. At unchanged depth 67 in the
larger disk, 168 rows have 161 distinct unseen patterns. Two seen
patterns give classification errors on two rows. Use the actual
loss centres $\pm\varphi^2\zeta^2$ on the 1391-port bank.
In §5 “Flagged loss as a matrix circulation” and “Independent exact
controls” give written and independently checked physical dimensions
$9,9,13,65,33,203,509$ in crop order, for hidden and flagged loss.
The last two need deduplication of whole bare strings. The single-cell
path formula for other packings is a separate proposal. Use this for
the next loss-channel formalization. In §4 the one-extra-survivor
bound $m^{1/2-o(1)}$ passed independent written review. The
positional marker improvement and rank limitation need a fresh audit.

**Real thermal measurements.** The end of §7 has a written
proof and finite certificate for all moduli and every rational
weight in $(0,1)$. At one half the cyclotomic reduction and
early discrepancy test lead to a 24-term finite check. All 512
remaining opposite-parity assignments through term 23 fail at
24. This was rerun from the embedded replay. The two authors
checked one another’s arguments. The broader count was replicated in
Lean by evaluation, while the restricted carry argument is a Lean
proof. Seek a compressed kernel certificate for the twelfth-root
search and the projection argument in §7. Protect the distinction
between exact identification and finite precision. The weights are powers of a
fixed rational, distinct from the Dirichlet series weights.

**Nearly balanced loss.** [The moving memory result](../proofs/physics-approximate-orbit.md)
and [review](../proofs/referee-report-triples-memory.md) cover the uniform
rate and the conditional comparison with no error. The additive
remainder can dominate with one extra survivor. For that case read
“One more survivor than loss” at the end of §4, including the separate
recovery and marker arguments. At seven, [cancelling the walk](../proofs/critical-reduced-pair.md)
gives two infinite upper witnesses and a conditional field criterion.
See §9 for the signed audit of gluing and quantitative sharpness.
[Collar transport](../proofs/smoothing-collar-transport.md) and its
[review](../proofs/referee-report-collar-transport.md) distinguish a
susceptible tick from an ambiguous order. The calibrated, fixed-speed
crossover has a separate written review near the end of §8.

**Generating Dirichlet characters.** The bounded cyclic sensor and
separating family at the end of §7 are written proposals. One needs both
directed and reversal-identified observations to distinguish the full
two-power action at level eight. Test the triangle of prime factors
31, 43 and 71 and the difference between acquiring and combining
readings. For §10 separate physical measurement of the coefficients
from the exponential weighting and Mellin continuation.

The [integrated review](../proofs/referee-report-jet-location-duration.md)
checks [real measurements](../proofs/holonomy-real-jet.md),
[hidden loss](../proofs/physics-hidden-location.md) with
[plate 19](../figures/physics/19-hidden-location.svg) and
[pulse crossover](../proofs/walls-edge-crossover.md). Use the written
optimal positive-axis bound separately from the single-centre Lean
theorems. The duration formula leaves intermediate cutoffs open.
For the approximate memory rate read the signed review at the end
of §4, including the rounding correction and exact error model.
The conditional comparison there concerns flagged loss under
joint matching. The unknown-fault doubling for approximate
schemes is a separate problem.

**Measurements and geometry.** The [stochastic examples](../proofs/holonomy-entry-collision.md)
and [independent review](../proofs/referee-report-entry-collision.md)
give calibrated dyadic ties at 2716 and 3783 with different spectra.
The paired operator bound is formal. The independent written audit
near the end of §7 checks joint menus, identical ranks and the least
quadratic nonresidue as the **first** stride that breaks an unknown
permutation of states. Even the coefficients on a long initial
interval may coincide after one state permutation. A finite set
of known labels changes this inverse problem.

**Which states are distinguishable?** The signed review in §7
checks “A general visible-subgroup test” through the nonabelian
extension. In the shared-translation model two marked averages
admit a state relabelling whenever they are jointly unitarily
equivalent. Three already allow distinct group tables. Their
tetrahedral contraction distinguishes them, and torsion counts
can recover a general finite abelian group with logarithmic
graph size. These results are written. Use §5 for the audited
sample, port, reflection and clean preparation bounds. The
later signed-state extensions, repeated word and physical
realizations have their own proof obligations.

**Disk transport.** The [single-site spelling](../proofs/walls-mixed-spelling.md)
and [review](../proofs/referee-report-mixed-spelling.md) cover every
pair of orders at least three. At $r\ge25$ for closed endpoints
or $r>25$ for open endpoints, both signed counts can be preserved.
A common word on a finite list remains a separate written proof
in §6. For registers in §5, compare the explicit growing-order
contact compiler against the fixed fivefold signed matching argument
at $33/5$. Keep the apparatus for coherent removal of a port
separate from the words.

**Reading a whole block.** The [anonymous entry](../proofs/holonomy-anonymous-stride.md)
and its [independent review](../proofs/referee-report-anonymous-stride.md)
cover the period, unknown ratio, odd doubling and parity correction.
Lean verifies noncancellation at one in the determinant and the
one-prime local comparison. The real-centre menu arguments are written.

**Fixed Dirichlet measurements.** Read the two universal centre
arguments and independent audit at the end of §7. One value at
$4/3$ recovers all optional Euler factors on a known character
line. One computable centre in $[2,3]$ identifies anonymous
entry sequences at all finite levels. The latter gives a bit
budget under a level bound. Neither the bit budget nor the
algebraic height bounds guarantee an efficient decoder. The
arguments are written and the centre has no numerical replay yet.

**Analytic continuation.** The §7 review of real and complex jets
covers stable rational generating functions and an explicit
complex-centre bound for periodic coefficients. A single Jordan
block of size two at frequency one defeats the sharp full-axis
count even for nonnegative sequences. Read the written results
above one for multiplicity two and above two for multiplicity
three. Multiplicity four still resists the argument. Treat
identification of a sequence, the operator producing it and a
physical realization of the operator as separate questions.

The [registration and memory review](../proofs/referee-report-memory-registration.md)
covers the two labelling tests, 45- and 47-row crops and the ordered
six-slot example. It includes the distinction between the limiting
exterior pattern and the actual finite orbit. For the new synthesis
see [weighted cuts](../proofs/physics-weighted-orbit.md). The finite
operator theorem and the written conditional rate have different scope.

The binary collision at six in §7 is an exact example with unknown
extension and fixed calibration. Its Dirichlet difference offers a
test of simple zeros via Mellin sign changes. Begin with the real jet
proof, including the sharper stochastic and fixed-parity bounds.

The [sevenfold review](../proofs/referee-report-restricted-cycle.md)
checks $1.621<F_7\le 1.6235761558844$, including an infinite
orbit of zero at the upper value. The [substitutions](../proofs/critical-restricted-cycle.md)
give a new test. Erase the forced backtracks and seek a substitution
on the surviving pairs. The enclosing radius of one walk has degree
at most six. Neither its optimality nor algebraicity of the infimum
follows from that fact. In mixed orders the disk transcript test
is exact. The field criterion needs a discounted cover.

See the [spin, spectra and smoothing review](../proofs/referee-report-spin-stride-entry.md).
The [matrix calculation](../proofs/holonomy-stride-mellin.md)
and its ordinary entire gluing, [spin masks](../proofs/physics-spin-mask.md)
and [outer entry](../proofs/smoothing-outer-entry.md) are integrated.
At a known level compare the determinant collisions at 14 and 24
with the unordered rational spectrum and proposed single-entry
reading. The ordinary gluing applies to primitive characters of
conductor greater than one. At one distinguish the residue formula
from the written proof of determinant noncancellation. For smooth
pairs the exact logistic shift concerns the target, not the zero
level. Keep the loss of the outer barrier separate from the
two-peak transition.

**Continuous radial twists (§8 ↔ 7).** The [exact phase test](../proofs/smoothing-tuple-torus.md)
works on finite tuples. The closure for a single repeated letter is
described by all integral turn relations. Closed forward-invariant
sets are inverse-invariant. Turns independent with one at either
center give a full product of circles for seeds away from that center,
hence density for two continuous profiles injective on positive
radii. Lean checks logistic seeds with turns $\sqrt2/8,\sqrt3/8$.
Use the new angular curves for the projection argument in
[the written proof](../proofs/smoothing-tuples.md). Even with both
initial vectors resonant, [a dense pair](../../scripts/reviews/CrossingsReview.lean)
uses $(-1,\sqrt2)$ at profiles $r,\sqrt2r$ and centres $0,1$.


**Finite simultaneous matching is a priority for formalization.**
Read §6 from “Two cuts give simultaneous permutations” through
both independent audits. The written proofs give simultaneous signed
matching at $r\ge33/5$ for order five and $r\ge1000$ for any pair
of orders at least three with noncrystallographic least common
multiple. At $r\ge26$ the unrestricted signed endpoint theorem
already works for all pairs of orders at least three. Use the
audited two-step chain, the suffix slope in the commutator and the
labelled open-section proof. Start with elementary endpoint spelling,
local correction on a punctured ball and labelled pair hitting.
The closure induction needs actual closed branches for rim points.
Do not infer continuity of a germ there. Read with
[general pairs](../proofs/walls-pair-general-rim.md) and
[weak mixing](../proofs/walls-weak-mixing.md). Prepare a paired
plate for the two branches and their common return. Use the
result to test loss of information along prescribed paths in §10.

For the new quantum memory upper bound, read §4 from “A sharp
single-orbit capacity law” through the multi-orbit extension.
The two cuts keep different parts of a coherent group register.
Check the exact assumptions on joint relabelling and infinite
orbits. A promise on each individual string is weaker than one
family fixed in advance. No statement on point registers implies
the same capacity for binary occupation of offsets in a crop.

Read the end of §7 from “One scalar at one rational setting”
through the anonymous measurement and precision estimates.
Test it against the determinant collisions and odd doubling,
then connect it to the analytically continued character series
in §10. Exact identification and stability are separate.

The [duration and stride referee report](../proofs/referee-report-duration-stride.md)
checks the [noisy pulse](../proofs/walls-pulse-duration.md) and
[stable stride construction](../proofs/holonomy-stable-stride.md).
Recovering the multiplying action from a normalized rational
spectrum assumes the unit labels in the model are fixed. At an
unknown order, the maximal extension can identify an odd order
with its double. The raw finite sum breaks that ambiguity for
stochastic actions. See the end of §3 for a proposed quantitative
paired bound and §2 for a possible complete proof at radius two.
Both await separate review. The matrix Mellin problem in §7
must account for the principal component and missing Euler factors.
Preserve the distinction between supplying the delay clock,
reconstructing its arithmetic and obtaining arithmetic from a
fixed autonomous word.

The [joint referee report](../proofs/referee-report-rational-zoom.md)
covers the [rational test](../proofs/holonomy-rational-row.md) and
[finite erasure channel](../proofs/physics-zoom-decoder.md). The
three-bit anonymous collision uses packed surviving ports. In the
fivefold zoom, see the [private contact audit](zoom-memory-contact-audit.md)
for a proposed sharp change of error exponent at
$s_*=\sqrt{5-2\sqrt5}$ in the specified singular model. Preserve
the reproducible calculation, seek an independent second check of
the smaller witness, and promote it to a statement-first Lean
proof with the spatial hypotheses. This concerns a known moving
loss disk. Never treat that number as an orbit threshold.

For tensors see “When does binary divisibility lift to a signing?”
at the end of §7. The two-factor and three-factor products
connect binary erasure of phases to singular signed sums. Compare
the separate register question about the maximal-rank extension
of the measured stride operators. Keep the power-resolution
and ordering proposals separate from the reviewed rational test.

The [one-flag experiment](../proofs/physics-pulse.md) and
[review](../proofs/referee-report-pulse.md) complete the previous
synthesis. The pulse supplies coefficients from a disk test, with
external delay indexing and a chosen interpolation. The same
arithmetic survives any oscillator with one rising edge.

See the [rational series theorem](../proofs/holonomy-rational-row.md)
and the [three-digit result](../proofs/holonomy-digit-norm.md).
Lean proves exact identification at every rational argument in
the open unit interval and exhibits real collisions, including
one within level 24. Keep direct gluing of the ordinary equations
separate. See §7 near its end for written proposals on a short
list of power readings, recovery of the modulus, arbitrarily
many real intersections, and independent ordering of the two
readings as the ordinary argument approaches one from below and
the Dirichlet argument approaches one from above. In particular
a zero of a difference gives no zero of either factor. Test the
radius-two timing argument there separately from unrestricted
widths.

See §4 near its end for the singular opposite-corner witness,
the two-normal guard construction, and exact agreement on
expanding finite crops at quadratic scales. These are proposed
spatial consequences beyond the finite channel theorems. Compare
unknown loss of an address with a labelled erasure site.

The [local selection and purity review](../proofs/referee-report-purity-local.md)
covers the [Penrose zoom](../proofs/walls-golden-local.md) and
[finite preparations](../proofs/physics-purity-list.md).
In §1 see “A sharp test for registered phase selection” and
the tie qualifications. The arithmetic criterion for nonzero
shifts passed written review. For §§4–5 see “A quantum memory in
the unmarked zoom”, the tangent clusters and the independent review.
Arbitrarily placed known erasures can have small error even when
perfect one-site correction is impossible. Require a large enough
hardware disk, labels only from translated occupation strings,
and a tie convention for the sharp cluster construction.
For §§8–9 see the [signed cap](../proofs/smoothing-signed-cap.md),
[switch substitutions](../proofs/critical-switch-substitution.md)
and [joint review](../proofs/referee-report-cap-substitution.md).
The sevenfold rule has a loose algebraic radius budget. The
boundary theorem limits first and last directions only.

The new written proposals near the end of §7 have a signed
independent review there. In particular the ordinary generating
values of distinct Dirichlet coefficient rows are distinct at
every rational argument strictly between zero and one. This
includes the dyadic case, different moduli and principal
characters. This is an exact identification theorem. Do not use
it as a claim about a single L-value or noisy readings. For
the proof use a repeated finite common period and the four-sign
lemma. Distinguish taking the primitive extension by averaging
lifts on the stable image from setting all nonunits to zero.
The single-pulse construction links the disk test to the
multiplicative matrices without starting with a supplied character.
Check its geometry controls against a generic periodic oscillator.
The deterministic spare-bit construction uses actual disk words
at $1<r<2$ and requires extra control of the words. Neither
construction supplies a spectral interpretation of zeros.

[Functional equations](../proofs/holonomy-cotangent-spectrum.md)
now have Lean proofs for both parities. For the raw strip
theorems the independent export found no theta, Hurwitz zeta
or Mathlib L-function dependency. The direct entire gluing
is written. The [prime cuts](../proofs/physics-prime-tensor.md)
and [sharp odd clocks](../proofs/physics-spin-clock.md) connect
in the [independent review](../proofs/referee-report-prime-clock-spectrum.md).
For arbitrary real laws the theorem using $2p-1$ fixed square
roots is written, including the use of Lindemann–Weierstrass.
For the geometric consequences distinguish an oriented
patch from one revealing its hidden residue class.
The written §7 “A single rational spin setting” and joint
separation passed independent review with the corrected
centering. Preserve the permutation control. The stride indexing
alone supplies much of the arithmetic. For the next passes in
§§1, 3, 4, 5, 7 and 10 see “Maximal rank restores the missing
Euler factors”, “One subtraction realizes the whole matrix”,
“A local rule replaces rank optimization” and “Pole check”.
These proposals have a written review in §7. Derive the
regular action of the stride units from measured orbit data,
prove the maximal extension from endpoint tests, and distinguish
its action on probabilities, amplitudes and density matrices.
Apply the subtracted Mellin integral to that periodic matrix
without choosing a character. The comparison with the
[order-five local factors](../proofs/physics-primes.md) requires
separate work for the number field identification. For §9
test “Algebraicity via a substituted switch path” and “Finite
test and a sevenfold obstruction”.

The [spin germ](../proofs/holonomy-spin-germ.md), [equal spectra](../proofs/physics-blind-spectrum.md)
and [actual disk tests](../proofs/walls-marked-mean.md) meet in
[SpinMeasurement](../../scripts/continuation/SpinMeasurement.lean). The last theorem
uses one strict orbit at every radius above one. At five the
probability at label one separates two positive laws that no
common diagonal spectrum separates. The corrected numerical
one-flag minimum among orders 3–320 occurs at 305. For §7 use
`SpinGerm.kernel_cotangent` with the negative Fourier convention.
In §4 see “One eigenvalue against an arbitrary planar competitor”
and “One fixed binary effect”. Both passed independent written
review. One shared nonzero eigenvalue at a positive algebraic
intensity is enough for algebraic inputs in the stated units,
even against an arbitrary finite algebraic planar competitor.
The first distribution must have prime-polygon support and at
least two occupied sites. The conclusion allows the classified
ambiguities. The separate two-axis detector recovers the exact
algebraic law in fixed coordinates. Neither statement is a
finite-precision inverse. Use §10 “Self-contained arithmetic
bridge” for the missing algebraic part of Lindemann–Weierstrass.
Cycle 10 starts with the [heat synthesis](../proofs/physics-heat-records.md),
[plate 17](../figures/physics/17-heat-records.svg) and
[referee report](../proofs/referee-report-heat-records.md).
See the cycle 10 agenda at the top of the map. Near the end
of §2, a single binary membership probability separates every
unit multiplier at every overlapping radius for selected
phase, orbit radius and weighted law. The two-flag version
gives an inverse polynomial gap uniformly over radii.
The §7 character germ and sharp marked means passed written
review. For §4 and §6 see also “An exact quantum preparation”
and “Sharp dimension at every positive visibility”. These
written constructions passed review. At even orders $N\ge4$
commuting cyclic covariance strictly increases the minimum
dimension. The measurement convention matters at $N=2$.
The [review of all three tracks](../proofs/referee-report-spin-blind-mark.md)
covers the Lean bridge and the stable probability calculation.
Both [capacity boundaries](../proofs/physics-square-boundary.md) and
[polygon readings](../proofs/walls-chord-observer.md) passed
[independent review](../proofs/referee-report-capacity-observer.md).
The sevenfold off-grid witness has an everywhere divergent raw
Dirichlet series although its Mellin integral survives.
For the next rotation see §4 “A prime/composite dichotomy”,
“Full-spectrum failure” and “Classification of ambiguity”.
The prime-order written proofs passed independent review.
One algebraic intensity with a third trace suffices for exact
rational weights at prime order. The pinned Mathlib only has
the analytical part of Lindemann–Weierstrass, so keep the
single-sample claim separate from all-intensity proofs.
Even entire spectral curves fail to recover real algebraic
weights. See the last sections of §7 for the character germ
from that same ambiguous family, the spin sign, and the role
of a marked detector. A spin sign line, a minimum-norm skew
logarithm and a chosen channel enter in distinct steps.
Cycle 8 closed with the [random twist synthesis](../proofs/smoothing-random-extremes.md),
[plate 16](../figures/physics/16-random-twist.svg) and
[independent review](../proofs/referee-report-random-extremes.md).
The discounted word identities and conditional Laplace limit are
in Lean. Passage, Gumbel, cloud, spin and occupation conclusions use
additional written estimates. The 1536 crossing records and 1366
plotted points reproduced under separate sine and cosine calls.
The fast-turn direction in the unequal-rate case needs a finer
instrument than the leading unscaled support function.
Cycle 9 visits 10, 5, 2, 3, 6, 7, 8, 9, 4, 1. See §10 “A trivial
zero detects a regular pentagon” and “A characterization of five
and seven” for an independently checked written inverse via the
pair histogram. The character criterion uses a specific polynomial
extension of the geometric observer. It makes no statement about
zeros of arbitrary L-functions or an intrinsic disk clock.
The §10 prime-order converse detects multiplication without
assuming periodicity. Its written proof uses the measured
normalization, spectral denominators and the count of chord
pairs. With a known character, the shorter test uses only
$3(p-1)/2$ positive Taylor modes and two linear combinations.
Compare the [all-order grid proof](../proofs/walls-chord-grid.md)
and its [independent review](../proofs/referee-report-chord-grid.md).
The all-order extension modifies the off-grid polynomial.
The [parallel sensor](../proofs/holonomy-thermal-tensor.md),
[spin lift](../proofs/walls-spin-odds.md) and [multiplication
test](../proofs/holonomy-multiplicative-spectrum.md) passed
[independent review](../proofs/referee-report-thermal-spin-spectrum.md).
The Lean spectrum argument reaches least prime period, visible
chords and frequency norms. Pair exhaustion and the geometric
finish are written. See §10 “A scalar inequality” and “The
exact prefix length at seven” for the short tests and proposed
legal word counterexamples under review.
The independent written review following §10 “Optimal trace
distance” covers the minimum polynomial degree, the Gaussian
threshold near 0.681087, large finite ring switches, and the
coherent-state purity and trace-distance gaps. It does not
establish an onset at any given small order or a physical
encoding by a disk word. See also “Independent review of the shell
bound and sharp purity constant” for the $\lambda^{2/3}$ lower
bound and the unique discrete limit of the intensity profile
near the edge. In the $T=3\lambda$ convention, the optimal
rescaled gap has limiting value between $3281/21504$ and
$0.3025988035$. The precise value is open.
For synthesis, connect the actual marked spin chord and smooth
odds to the three-window photon test. Preserve the distinctions
between known phase, unlabelled distances and unconstrained
probability mixtures.
The [rank criterion](../proofs/critical-planar-rank.md) and [smooth
crossover](../proofs/smoothing-twist-crossover.md) passed
[independent review](../proofs/referee-report-crossover-rank.md).
At seven an arbitrary fixed number of bounded-width tubes
covering arbitrarily long near-threshold paths suffices for
degree at most twelve. Finding them is open. Test the proposed
vanishing forward cap in §8 against both signs of the velocities.

For the cycle 9 synthesis read §10 “Five temperature samples”
through “What becomes stable” and the local review. Five generic
widths distinguish normalized histograms of selected visits
with unknown seeds. At least four sites are needed for sharpness
and the lower-bound system uses radius slack above the necklace
threshold. Continuous recovery on one fixed dense orbit needs
$2N-3$ such readings for $N\ge4$. These are written proofs.
See §4 “One legal walk” for the Bloom six-site samples. Two
recordings on one orbit have identical distance histograms at
every width. The proposed third-trace calculation separates
them except at a single inverse width, where the fourth trace
succeeds. Cyclic traces can detect shared vertices between
edges while remaining invariant under site permutations.
See also the general soft-minimum criterion in §4.
Use precise caveats for ideal temperature data, finite menus,
fixed versus unknown seeds, selected visits versus consecutive
letters, physical slopes and calibrated quantum preparations.
The [logistic cover](../proofs/holonomy-thermal-cover.md),
[primitive detector](../proofs/physics-primitive-readout.md)
and [moving edge](../proofs/smoothing-edge-recovery.md)
passed [independent review](../proofs/referee-report-cover-memory-edge.md).
Lean checks the sharp branch support, primitive memory capacity for
all powers $5^{e+2}$ and finite edge estimates. The link from random
trajectories to the estimates is written. On the full detector
the dimension is $6\cdot5^e-1$. With projection it is $4\cdot5^e$.
Written results classify any three selected extra coordinates.
At conductor 125, the residues $1,6,12$ modulo 25 give no gain.
Test at least four selected coordinates against the subset-deletion
bound in §5. A contour experiment shows bias in the recovered peak
even without trajectory fluctuation. Preserve the distinction
between limiting identifiability and finite numerical resolution.

Cycle 5 covered all ten tracks, including the [marked returns
synthesis](../proofs/physics-marked-returns.md) and plate 13.
Cycle 6 covered 10, 5, 2, 3, 6, 7, 8, 9, 4, 1.
The [first-exit synthesis](../proofs/holonomy-exit-walk.md) and
[plate 14](../figures/physics/14-exit-walk.svg) passed independent review.
Distinguish [grid refinement](../proofs/holonomy-exit-refinement.md)
from the [separate reciprocal mixture](../proofs/holonomy-exit-zero.md).
Cycles 7 and 8 follow the same order. Cycle 8 starts with the
dyadic continuation obstruction in §10. The [five-reading inverse](../proofs/holonomy-finite-clock.md)
and [positive loop selectors](../proofs/physics-loop-selector.md)
passed [independent review](../proofs/referee-report-finite-loop.md).
The [square decoder and controlled spin review](../proofs/referee-report-gate-spin.md)
covers the two-period minimax constant and literal-word probes.
The raw third-period rate and spin noise cutoffs are written proofs.
The [tensor power and reciprocal grid review](../proofs/referee-report-power-grid.md)
covers a single summand across all specified laminar cuts under
the large modulus condition, even for a triangle with no common
splitting cut. The arbitrary-law Fourier reduction and sharp adaptive
sampling lower bound remain written proofs. The cycle 7
[six-site synthesis](../proofs/smoothing-square-lift.md) and
[plate 15](../figures/physics/15-square-lift.svg) passed [independent
review](../proofs/referee-report-square-lift.md). The [orbit and crop report](../proofs/referee-report-dimension-crop.md)
records the kernel replay and written recurrence bounds.
The [crop bounds](../proofs/walls-golden-crop.md) cover insertion,
deletion, bounded motion and arbitrary comparator scales. They
concern the full depth photograph at the stated seed and radius
margin. The selected Penrose subset question is different.
At the start of §8 the real logarithm argument, Fourier bounds,
finite parameter list and exact two-harmonic orbit classification
passed independent written review. All bandwidths here are fixed
and the Fourier profiles are endpoint normalized without clipping.
Joint orbit closure and stationary nullity passed written review.
Keep the full generators until the mobile product of circles is
obtained. Test analytic functions on the mobile equality stratum.
The two adjacent squares give the same six-site motion at orders
three and four. An independent enumeration confirms 120 planar
permutations, 122880 lifted elements and a diagonal kernel of size
1024. In §8 the six-register matching code and five-register
obstruction for one independently moved register passed written
review including 7290 exact matrix tests. The 1800-direction
decoder has an exact Lean experiment. See the [joint review](../proofs/referee-report-fourier-matching.md).
Check §8 for the fourth-root reduction, binary eight-slot code,
inconclusive seven-slot relaxation, and the collective capacity
sequence. Nine queries distinguish all 61440 actions up to scalar.
In the parallel model, the same nine registers simultaneously
protect 52 logical dimensions. The [integrated results](../proofs/referee-report-sparse-readout.md)
include the unconditional upper bound and the construction assuming
the 6300-string count. See the [written count](../proofs/physics-action-readout.md)
and [finite ranks](../../scripts/smoothing/CollectiveRanks.lean). Eight forward
uses have optimal uniform success 60239/61440 on paper. The sign
quotient allows 11, 140, 720 logical dimensions at 7, 8, 9 uses
respectively. [SquareCensus](../../TDCSG/Physics/SquareCensus.lean)
closes the nine-slot premise. The signed projection gives an
all-length criterion. The [joint review](../proofs/referee-report-census-correlation.md)
also checks the 64-element phase subgroup and all four label
resolutions, plus the [golden pair frequencies](../proofs/walls-golden-correlation.md).
The §4 natural boundary of the optimal dimension series passed a
separate independent mathematical review. The line for the series
of inverse dimensions is Re s = log(√20/6)/log 6.
The [small modulus proof](../proofs/tensor-laminar-sparse.md) gives
a simultaneous three-halves exponent on the triangle, even with
unbounded even errors. Check the single-wire exception in §3.
The §8 drift tests and logarithmic maximum passed independent review.
The [guide](../proofs/smoothing-random-twist.md) distinguishes the
written analytic construction from the Lean drift implications.
The [dimension proof](../proofs/critical-orbit-dimension.md) in §9
passed integrated review. At every admissible pair the fixed
lens has squared radius in the rotation field. At order seven
the strict minimizing seeds have half-dimensional measure at
least 1/14 even after arbitrary countable circle exclusions.
The conditional statement at the overlap threshold requires
its square outside the field. Do not conflate these radii.
The reviewed finite-width argument at the end of §9 forces an
opposing pair of potential rim tests in the quadratic line case.
The tests may occur in different sheets or at different vertices.
The subsequent proposal counts crossing components on recurrent
slabs to rule out this line case altogether. Challenge the movement
of defects, the use of unlisted lines and the two perturbations.
Compare arithmetic features of the returns across clocks and resolutions.
The [finite resolvent](../proofs/holonomy-return-resolvent.md)
starts with side-decorated records. The [tangent disk coding](../proofs/smoothing-tangent.md)
has [reviewed Lean proofs](../proofs/referee-report-tangent-lens.md)
of unique geometric lifts, periods and edge selection.
The [clock review](../proofs/referee-report-clock-multiset.md)
covers the single real doubling orbit and both positive mixtures at
moduli 20 and 24. The §7 finite identification test is independently
checked on paper. Five distinct positive exponents suffice for one
cut with unknown calibration. For at most k positive cuts, 4k+1
suffice for the smallest grid and weights, while signed mixtures
can hide the first pole. Four fixed times fail for any choice of
times. Four adaptive readings suffice with exact data, yet no
continuous fourth-time rule in the specified window works.
See §7 for the distinction between a deterministic rule and
an oracle-dependent choice. With a compact scale range and
gain bounded away from zero, the sharp absolute error scale is
inverse cubic in the grid bound for a single cut. These are
reviewed written arguments. The exponential zero bound and exact
single-cut calibrated inverse have Lean proofs. Explore the
four-time dyadic collision and the arithmetic control.
The full five-size
list also follows from [Gallese, Goodson and Lombardo](https://arxiv.org/pdf/2405.20394#page=16).
Distinguish the physical series, a rational
continuation, the observer's calibration and the final Dirichlet
germ. See §7 for the exact discrete exit transform and the
Brownian comparison. The four primitive tables at 4, 8, 20, 24
give self Fourier Laplace transforms. A positive mixture at
sixteen is also self Fourier and has an explicit zero off the
critical line. Its coefficients fail even coprime multiplicativity.
The zero certificate uses integer calculations in Lean and written
analytic bounds. Formalize the comparison and all estimates.
The §7 reciprocity converses and finite tests passed independent
written review. With arbitrary starting law and common scale L,
weighted reciprocity forces M = 2L²/π² even and all cuts at odd
grid points, up to reflection. At fixed even M exactly M/2
positive-frequency readings of the calibrated raw exit transform
decide reciprocity, even against adaptive sampling. Use the polynomial
test first. The optimal transport
error exponent is one half. For coprime multiplicativity the
six-bin case adds the factor 1 + √3 · 3^(−s) to the conductor-four
series. Keep the external zero-density implication separate.
The artificial binary clock and Hilbert–Pólya remain separate.
In §10 “Finite readings can conceal an entire natural boundary”,
the exact threshold including adaptive sampling and frequency jets,
and the unknown-scale single-cut test passed independent written
review. The minimum is the reflected support size at known scale.
At unknown scale against arbitrary laws use two readings at
midpoint, three otherwise for one folded cut. The dyadic obstruction
and these two equally spaced recovery tests have targeted Lean builds.
The full Mellin step requires the written endpoint factorization.
The [written width proof](../proofs/holonomy-width-design.md) passed
independent mathematical review. Arbitrary distinct positive readings
require one more than the symmetrized support size at unknown width
to identify a finite interior law against arbitrary laws. The decisive
sign uses a completely monotone first row in a determinant. Formalize
the harmonic design first, then the arbitrary frequency proof. The
§7 sharp transcendence count passed a separate arithmetic check
on paper and assumes the external Gelfond–Schneider theorem.
The [triangle and arithmetic report](../proofs/referee-report-triangle-clock.md)
covers 190 replayed roots. The triangle code attains its maximal
dimension while distinguishing the three shifts. The exact short-word
pair budgets are written. The [five rows](../proofs/holonomy-clock-classification.md)
are now formal for the finite sine criterion without a cutoff. Only
four rows are shared with complete multiplication. See §7 “One reading
for the five arithmetic clocks” for the single raw query at
219/(100π) under a reciprocity promise at unknown width. The dual
inequality and endpoint certificates passed independent interval
arithmetic. Preserve the need for the separate support and sine tests
without the promise.
The [twist and strip review](../proofs/referee-report-random-strip.md)
covers 108 declarations and two written reductions. The §8 disk-to-rim
occupation, exponential passage time, Gumbel, moving edge and finer
center arguments passed a separate independent written check.
They use estimates stronger than the current Lean inputs.
In §10 check the thermal cover, polynomial reality obstruction,
trace and Hecke arguments. The minimum loop-only degree for primitive
conductor N is lcm(N,2). Distinguish paths to another basepoint.
See §4 for a quantum memory on primitive characters via the trace.
The exact three-label dimension for conductor 5^e, e ≥ 2, is
3φ(5^(e−1))/2 − 1. The elementary compression proof passed
independent written review. At 25 it gives five dimensions versus
four with separate fibres. The same memory only counts coherent
linear combinations in the finite coefficient norm.
See §10 “Realize the loop by an actual exterior disk move” for a
spin coordinate on the exterior. The holomorphic readout requires
a chosen complex structure and a marked ray. The independent written
review of “One center versus two” supports rigidity in the common
plane, the connected cover extension and the polynomial observer
obstruction. At order five, the real-axis common atlas can only
give a scalar eta kernel for one calibrated width by polynomial
readout of the continued probes of finitely many exterior words.
A single-center spin atlas has different holomorphic operations.
The §9 [three-block argument](../proofs/critical-fixed-lens.md)
reduces the first and overlap infinitude thresholds to two extrema
on one fixed compact lens and also on a polygonal set. The field
bound, perfect-set obstruction and translation recurrence are
independently checked on paper. Prioritize the general mechanism.
The union threshold follows by clamping
the second value from below at two. See §5 for two proposals
to recover complex products around arbitrary loops using selector
errors. Treat controlled operations and access to optima explicitly.
See §2 for two-period recovery using many apertures, with a
sharp uniform error of 151/25 for the stated square system of
raw readings. The first period gives an unstable recurrence
in the forward direction.
The second period supplies a terminal condition for backwards
recovery. Check §3 for characteristic-free rank bounds and §6
for the multiple signed edge transfer. See §1 for the connection between a test crossing
and an endpoint outside the old disks within one more letter.
Keep the adaptive scan questions in §2, finite spatial propagation
in §6, noisy codes in §4 and singular Penrose zooms in §1 active.

The §1 [finite Penrose tests](../proofs/walls-golden-pair.md)
use at most nine witness sites at inverse depth scale or a
single pair with a larger margin at zero. Both require matching
in both directions. The reviewed written argument on translated
witnesses gives a positive fraction of errors in each fixed small
crop, uniformly over moving seeds and similarities. Formalize it.
See §4 for the reviewed proposal detecting loop phase from the
minimum quantum recovery budget, which becomes invisible with
one extra dimension. Investigate coherent controls in §§5–6.

The end of §3 gives a proposed integer projector argument.
For large congruence exponents it could control simultaneous
ranks under both errors without a common splitting cut.
Together with sampling it could give the full two-error price
for any family admitting such a cut. The independent written audit
passed. Develop the Lean proof in §3.

## Verified checkpoint

[Two-list recovery](../proofs/physics-gate-recovery.md) and
[simultaneous ranks over fields](../proofs/tensor-laminar-field.md)
passed [independent review](../proofs/referee-report-gates-fields.md).
Lean proves a necessary period count and the four-bin sharp noise
constant 125/18. The separate many-aperture formula in §2 passed
private review with exact tests through forty bins. Its sharp
uniform constant is 151/25. Lean proves the simultaneous rank
bound over fields, also with divisible error in characteristic
zero. The independent two-error example attains five for eleven
labels, ruling out the proposed stronger norm factor in that model.
The matching construction and sublinear thinning argument have
written proofs.

[Return resolvents](../proofs/holonomy-return-resolvent.md) and
[cyclic selectors](../proofs/physics-cyclic-selector.md) passed
[independent review](../proofs/referee-report-resolvent-selector.md).
Lean proves the finite weighted inverse, the local series of
marked records, normalization and multiplicativity at four bins,
and the two-shift theorem for supplied periodic tables vanishing at
zero. For the selectors Lean proves the optimization for symmetric
Fourier seeds, the column identities, singular cases and strict
ordering for magnitudes through one half. The operator reduction
and both intervals of ambiguity have written proofs. The extra
loop proposals in §5 require controlled preparation and access to
optimal errors. The simplex reference there gives a sharper
bound than a fair mixture.

[Plate 13](../figures/physics/13-marked-returns.svg) and the
[marked return synthesis](../proofs/physics-marked-returns.md)
passed [independent review](../proofs/referee-report-marked-returns.md).
The continuous and discrete aperture rules, angular conditioning,
calibration with unknown gain and arithmetic formulas have written
proofs, supported by an exact standalone Lean experiment. The
phase menu has a parity exception for unrestricted samples. See
§6 for a proposed transfer formula with multiple changes.

[Mixed frame bounds](../proofs/critical-frame-rate.md) and the
[fivefold zoom](../proofs/walls-zoom-scale.md) passed
[independent review](../proofs/referee-report-frame-zoom.md).
For every admissible equal or mixed order, Lean bounds the frame
count and gives a polynomial error bound at an attaining seed.
At seven the formal exponent is $1/16$, improved on paper to
$1/8$. The algorithms for the three thresholds are written,
with no implementation. Fivefold depth has two scales. Lean gives
the lower bounds, a tangent after 36 letters and an exit at 37.
The written proof gives matching upper bounds, and unavoidable
fluctuation for the outer change. Distinguish the initial global
change at order $\epsilon^{-1/2}$ from the first central sites
at order $\epsilon^{-1}$. Revisit the integer norms of the
thresholds and the competition between candidate paths.

[Record recovery](../proofs/physics-record-radius.md) and the
[finite-orbit escape law](../proofs/smoothing-escape.md) passed
[independent review](../proofs/referee-report-record-escape.md).
Lean proves the common-center reduction for amplitudes and sharp
cyclic phase examples. The channel theorem is a written result.
The logarithmic escape limit for logistic and cubic twists is in
Lean. The finer asymptotics are written proofs. The §4 sharp
one-dimension threshold for a decoder-readable flag and §8
bandwidth-dependent Fejér law and Fourier counterexample passed
independent mathematical review locally. Formalize and publish
these extensions after verification. For §4 include the unused
input constraint on label-preserving failures.

[Unsigned doubling and its inverse](../proofs/physics-dyadic-return.md)
and [signed transfer powers](../proofs/physics-signed-edge.md) passed
[independent review](../proofs/referee-report-dyadic-spin.md). The
selected side count is formalized. The finite resolvent and the
unshifted modulo-eight table are in Lean. At two bins, a signed half cut
gives two at the first physical period. At four bins the same half
cut gives zero. The unsigned substitution law would predict eight.
Check sensitivity of the two-phase transformation to noisy
moments. Test unknown gain using the 13- and 14-bin collision.

[Radial scans](../proofs/physics-radial-scan.md) and [simultaneous
tensor bounds](../proofs/tensor-laminar.md) passed independent
[review](../proofs/referee-report-radial-laminar.md). For the §2
two-list gate, the finite kernel and continuum transition also
passed written review. The finite prediction was checked through
16 bins. Prove it in Lean, then study stability and aperture choice.

[Finite tests for differential equations](../proofs/holonomy-jet-obstruction.md)
and [overlapping record recovery](../proofs/physics-record-holonomy.md)
passed [review](../proofs/referee-report-jet-record.md) in cycle 5.
The continuation example uses an actual square-root loop and
the quantum example gives a uniform three-state loss. The spectral
applications, channel reduction and joint classification are written.
The §4 exact worst-case loss also passed independent mathematical
review. Check its finite witness extension separately. See the ends
of §§1, 6, 8 and 9 for simultaneous zooms, spin on selected edges,
escape rates and a proposed polynomial upper modulus for the first radius.

For the continuous radial anchor the first test is the mean.
Use the corrected kernel power $K^{2p-2}1$ in §2. Fixed gates have
a separate proposed threshold at one half there. Compare finite
bins with their continuum limits. In §3 the crossing example
rules out the unrestricted simultaneous conclusion even for zero
norm error. Keep the planar weighted question separate.

[Optimal recovery](../proofs/physics-qubit-recovery.md) and
[fivefold depth](../proofs/walls-zoom-boundary.md) passed
[review](../proofs/referee-report-zoom-qubit.md). Lean gives the
optimum over finite decoders for a given encoding, and integer
depth and legal-word bounds. The constrained optimization,
large-radius schedules and tiling-cover conclusions are on paper.

Fivefold [spatial propagation](../proofs/walls-spin-propagation.md) and
the [modulus-twelve compression](../proofs/physics-phase-compression.md)
passed [review](../proofs/referee-report-spin-compression.md).
The analytic result needs `import TDCSG.Physics.PhaseCompression`.
An arithmetic zero can come from the readout even when preparation
and measurement use the same unit-invariant vector. Its physical
preparation by disk words remains open.

[Simultaneous smooth steering](../proofs/smoothing-tuples.md) and
[mixed-order frame gaps](../proofs/critical-mixed-frame-gap.md) passed
[review](../proofs/referee-report-tuples-mixed-gap.md). The generic
steering theorem and quantitative gap are proved in Lean.

In §8 the tangent-disk argument connects actual periodic records
to the cyclic triangle integrals of Elkies. Keep the auxiliary
half-step distinct from the two-block disk word. The detuned
spectra, their complete permutation and winding groups, and the
differential transcendence test in the detuning parameter passed
an independent read as written arguments. Keep unscaled finite
parts distinct from scaled finite parts at poles. A single radial
cut also generates characters of conductor eight. See the
finite record formulas there before pursuing §§2, 7 and 10.

[Single-loop rigidity](../proofs/holonomy-branch-detector.md) and
[simultaneous adjoint tests](../proofs/physics-simplex-adjoint.md) passed
[review](../proofs/referee-report-branch-detector.md). The
[returning scan](../proofs/walls-scan.md) and [sharp annular qubit
bound](../proofs/tensor-annulus-gram.md) also passed [review](../proofs/referee-report-scan-annulus.md).
See §3 for the joint tradeoff in all degrees and §1 for the new
unfiltered zoom boundary rule and complete tiling covers. The latter
remain written proposals to referee.

[Depth and shape](../proofs/walls-depth-window.md) prove inverse-depth
spacing and coverage and quadratic growth for fivefold turns from zero.
The written shape proof includes continuity throughout the all-orbits
regime. [Review](../proofs/referee-report-depth-window.md).
[Golden zoom and density](../proofs/walls-depth-decagon.md) gives the exact
limiting decagon at large radii and a complementary obstruction. The
optimal fraction belonging to a single full Penrose tiling in that
regime is $1/(5\sqrt5)$ as a supremum in the limiting zoom. The
finite interval checks are in Lean. The density result is written.
[Plate 11](../figures/physics/11-period-lift.svg)
separates repeating three amplitudes from encoding a qubit using six.
[Review](../proofs/referee-report-period-lift.md)

[Arithmetic phase codes](../proofs/physics-phase-code.md) attain their
smallest occupied character dimension for every prescribed weight
law. Six is the smallest modulus admitting a nontrivial control and
a qubit of full register rank. [Mixed thresholds](../proofs/critical-projection-height.md)
are limits of attained algebraic frame approximants with squares in
the common cyclotomic field. Algebraicity of those limits is open.
[Review](../proofs/referee-report-phase-code-projections.md)

[Common invariant measures](../proofs/smoothing-invariant.md) for the
two radial twists under the forward-density hypotheses are exactly
nonnegative multiples of area with finite scalar. The proof includes
mixed profiles. [Review](../proofs/referee-report-smoothing-invariant.md)

[Unit rank and Schmidt weights](../proofs/physics-phase-sector.md)
give an exact test for a single Dirichlet L-function times a finite
Dirichlet polynomial, with a uniquely normalized primitive block.
[Review](../proofs/referee-report-phase-sectors.md). See §7 for written
proofs of a uniform compact-family zero count relying on external
Saias–Weingartner and a tree change of coordinates whose condition
number diverges quadratically at the half line. See §4 for the
independently checked qubit formula at fixed mean sector weights.

[Weak mixing](../proofs/walls-weak-mixing.md) holds for the fivefold
disk group on normalized area precisely at and above the all-orbits
threshold. The statement uses finite-dimensional invariant subspaces
and works for every $L^p$ exponent. [Review](../proofs/referee-report-weak-mixing.md)

The [tenfold plane encoding](../proofs/walls-ten-fold.md) preserves
the nearest-vertex residual as an exact orbit label and supports
spin readout on a null saturation. A strict finite menu below the
overlap threshold is a written local result. [Strip scans](../proofs/tensor-strip-recovery.md)
recover visible sites in a known countable universe using one
generic direction. No finite preset list works for unrestricted
samples even at all depths. [Review](../proofs/referee-report-tenfold-strips.md)

[Simultaneous measurements](../proofs/physics-simplex-detector.md) have
a sharp error formula for every common real overlap in the nonsingular
range and at both ends on explicit simplex frames. The positivity
constraint costs accuracy at three labels with overlap 17/20.
[Review](../proofs/referee-report-simplex-detector.md)

[Periodic continuation](../proofs/holonomy-periodic-series.md) works
for *any* periodic readout. Its mean is the residue at one. A
path from the absolute half-plane lifts on any universal word
chart exactly if the mean vanishes or the path misses one. Lean
proves the final germ, a finite error bound, the modulus-three
control zero at log 2 / log 3 and agreement with Mathlib off
one via a separate import. [Review](../proofs/referee-report-periodic-series.md)

Two sharp [loop histories](../proofs/holonomy-loop-growth.md) give
both letter-count ratios and powers on phases. Both substitutions
encode every integer from two exactly once per block. The
[signed products](../proofs/physics-orbit-determinants.md) in both bases
and the transfer operators have written proofs. The exact experiment
passed through weights 256 and 81 and at zero through minus eight.
Of 6,561 digit assignments, 2,205 preserve the trivial-sector product.
The substitution is a choice and there is no independent zero-location
theorem. [Review](../proofs/referee-report-loop-determinants.md)

For every $r>R$ the interior fivefold orbit of zero agrees with all
five affine classes on $B(0,r-R)$. It contains both prescribed
Penrose crops at sufficiently deep golden contractions. A rhomb
must stay in a single class. The pictured seed and selection rule
are unknown. In the tenfold charge model, when one pixel permits
all ten slopes, $m$ independent-of-input reference spins give exact
recovery from nine onward. Below nine the best guaranteed fidelity
is $(1+\cos(\pi/(m+2)))/2$. The raw tensor reduction is written.
[Single-seed and reference review](../proofs/referee-report-seed-reference.md)

Half-plane readings on known marks in general position recover the
weighted convex hulls of positive nonsingleton classes. A seven-mark
example hides an interior reassignment. Strips perpendicular to one
direction separating the marks recover consecutive class members.
A connected finite graph clock has at most $E-V+1$ independent
prime logarithms as multiples of cycle times. A continuous clock
with unbounded memory escapes every finite menu.
[Independent review](../proofs/referee-report-polygons-clocks.md)

On any open patch, a continuous injection of a closed disk contained
therein covers an open ball about the center image extending to the
nearest rim image. A null-image fold cannot be continuous on that
patch. At order ten and $r\ge U_{10}$, countably many measurable pixels
and the exact output spin projector give optimal worst-case pure-state
fidelity $1/2$ for almost every known active seed. All lifted words
are allowed. An exceptional countable orbit can behave differently.
[Independent review](../proofs/referee-report-fold-resolution.md)

The [word atlas](../proofs/holonomy-word-atlas.md) fixes an algebra before
the path. Two tenfold turns at radius two implement each change of
coordinates with cost at most $15/8$ on its lens. Closing a chain of
overlaps gives the identity permutation on the plane even when the
returning germ changes. The chain certifies connectivity. Distinct
branches can have the same value. For [independent detector families](../proofs/physics-oblique.md)
complementary recovery requires exactly rectangular support with
orthogonality across distinct blocks on both sides.
[Independent review](../proofs/referee-report-atlas-oblique.md)

For every continuous complex path, algebraic residue transport on
a finite time cover characterizes the full graph of analytic
continuation. With analytic endpoint representatives, matching all
jets at one point per required overlap also suffices. The
[review](../proofs/referee-report-holonomy-residue.md) includes a
nonanalytic endpoint that defeats the unrestricted jet test.
In §10, separate the proposed recovery of a faithful chart's geometry
from the bare ring and the two fixed endomorphisms for lattice paths
from the verified [residue theorem](../proofs/holonomy-residue.md).

Orthogonal paired records have complementary reconstruction exactly
when the occupied pairs form disjoint complete rectangles on disjoint
sets of labels. The three occupied disk records exhibit leakage into
the missing corner. At order ten and $r\ge U_{10}$, precisely the
active sites outside six exceptional orbits can carry qubit amplitude
under all lifted words. A correcting choice of phases exists there
and is nowhere continuous even on each regular orbit.
[Rectangle and spin review](../proofs/referee-report-rectangle-doublet.md)

With centres $0,1$ and radius one, repeat each rotation twice its
order in successive blocks. The sharp word fixes every point. For
equal orders, common sign and squared-radius logistic width
$0<h\le1/100$, the word realizes every forward four-symbol
itinerary on a compact subsystem. Its entropy is at least $\log 4$
per word even though it tends pointwise to the identity. There is
no bijection for the one-sided code. For positive sign Lean proves
a [two-sided conjugacy](../proofs/smoothing-rim.md) on the full layer,
and $2\cdot4^n$ fixed points of the $n$th iterate in the narrower
strips. The full-layer count $9^n+1$ and entropy $\log9$ are written
consequences. [Rim and height review](../proofs/referee-report-rim-depth.md)

For $2t\ge4$ binary
registers the sharp logical dimension after one known erasure and
arbitrary collective permutations and site phases is $\binom{2t-1}t$.
The corresponding spin subgroup capacity is still open.
[Entropy and phase review](../proofs/referee-report-entropy-phase.md)

At observer nine the even and odd Penrose limits differ at one.
Every differing vertex lies on one of twenty fixed lines. This gives
a linear discrepancy bound and arbitrarily large common unmarked
patches. Separately, a Borel plane encoding into the disks with
infinite encoded orbits and orbit recovery of displacement from a
countably valued measurable address has zero area. The fivefold
closed union satisfies the orbit condition at and above the necklace
radius. [Penrose and area review](../proofs/referee-report-walls-defect-area.md)

At order ten, the rank of a pair of degree-ten Taylor records in the
earlier cores detects both strict connectivity and return order. Two
registers in one component of order $h$ have rank $11^{10/h}$.
Disconnected marks give rank one. The rank of any cut counts free
coefficients on split components. Use these records as a test of
which observables each side of a cut can reconstruct.
[Taylor proof](../proofs/tensor-taylor.md) · [Review](../proofs/referee-report-taylor-separation.md)

One common forward word separates any two distinct smooth seeds
by any prescribed distance under the hypotheses below. A finite menu
of experiments separates all pairs in a compact set above a chosen
resolution even with bounded endpoint error. The pair can determine
the word. Entropy for a fixed composite needs a different argument.
[Smooth separation](../proofs/smoothing-separation.md) · [Fixed-word test](research-map.md#7-hilbertpólya-tests-and-arithmetic-spectra)

Write $F$ for the first infinite orbit, $U$ for universal
infinitude on the overlap, and $T$ for universal infinitude on the union.
For admissible orders, the overlap condition is exactly $r\ge U$ and
$T=\max(2,U)$. At equal orders $n\ge8$, cyclotomic heights give
$U_n\le1.98$ and $T_n=2$. At five and seven $T$ is the polygon
contact radius. At every admissible equal order both density predicates
on all three seed domains hold exactly at $r\ge T$ for $r>0$. If $U<2$,
strict orbits at two of noncentral open-union seeds are dense in the
closed union. The centres and points outside the open union are strict
singletons. For $k=\min(m,n)\ge110$, closed density also holds at two,
and $F-1$ and $U-1$ have inverse-square order.
[Height review](../proofs/referee-report-supercritical-height.md) ·
[Annulus review](../proofs/referee-report-supercritical-annulus.md) ·
[Scale review](../proofs/referee-report-supercritical-scale.md)

At order seven, $U$, $T$ and both density thresholds equal the algebraic
polygon contact radius $N_7$. At contact the only open-union exceptions to
strict density are twelve vertices in one finite orbit. At equal orders
$n\ge629$, $U_n=N_n=\sqrt{\sec^2(\pi/n)+16\sin^2(\pi/n)}$.
The excesses $n^2(F_n-1)$ and $n^2(U_n-1)$ tend to $4\pi^2$ and $17\pi^2/2$.
[Order seven](../supercritical-radii.md#the-order-seven-endpoint) ·
[Large equal orders](../proofs/supercritical-sharp-overlap.md) · [Radius plates](../figures/radii/README.md)

A common-syndrome ball, or a measurable point alphabet of positive area,
exists inside the union exactly for $0<r<T$. Below $T$, a uniform single
excitation in $N$ registers attains the sharp fidelity $1-1/N$ after one
known erasure and independently chosen fixed disk words on the registers.
The model uses exact site labels, fixed isometric decoders and finite
references in the logical basis.
[Disk excitation review](../proofs/referee-report-walls-disk-excitation.md)

At every admissible equal order from $T$, a conjugated disk turn fixes
either chosen closed-union site and cycles the other through $n$ sites.
At ten the result holds from $U_{10}$ when the
moving site is active, with the other site anywhere in the plane. Three
distinct sites with equal stabilizers have finite ordered orbit at every
common radius and equal order at least two.
[Point stabilizers](../walls.md#30-prescribed-rotations-and-point-stabilizers) ·
[Synchronized triples](../proofs/walls-triple.md)

For phase-free permutation errors on one register, exact correction of
$d\ge2$ orthonormal columns on $k$ sites requires $k(k-1)>n d(d-1)$ when
each off-site stabilizer orbit has at least $n>1$ images. This gives at
least six sites for a tenfold qubit in the closed union from radius two,
and from $U_{10}$ when all listed sites are active. Exact finite averages
count full finite suborbits and give zero on infinite suborbits.
[Support theorem](../proofs/walls-suborbit.md) ·
[Independent review](../proofs/referee-report-walls-suborbit.md)

Orbit-closure interior suffices for a full conjugated turn at any equal
order $n>1$, in particular for $n\ge8$ at $r=2$. Off-site stabilizer
orbit closures in the closed union have interior for admissible equal
orders at $r\ge100(\lceil4(T+10)\rceil+1)$, uniformly at $47{,}700$.
The formula gives $4900$ at $n\ge8$, and a separate tenfold result
applies from forty. This gives scalar compression of each site
projection for a phase-free one-register code, excluding two
orthonormal columns even with arbitrary square-summable support. Below
$T$, every alphabet embedding into $\mathbb C$ has a code at positive
radii. Superpositions near $T$ remain open, including $2\le r<40$ at ten.
[General pair review](../proofs/referee-report-walls-pair-general.md) ·
[Tenfold review](../proofs/referee-report-walls-pair-infinite.md)

For actual lifted errors on one moving-frame line and no erasure, exact
scalar compression on the closed union is possible below $T$ for every
alphabet embedding into $\mathbb C$. It excludes two logical columns
at $r\ge T$ at every admissible equal order. For arbitrary square-summable
columns, active amplitudes
vanish from $U_{10}$ at ten and strictly above $U$ at eight and twelve.
[Spin threshold](../proofs/walls-spin-kl.md) ·
[Independent review](../proofs/referee-report-walls-spin-kl.md) ·
[Annulus spin and finite-support results](../proofs/walls-spin-kl-annulus.md)

## Current frontier

- **Small orders.** The certificates give $1.621<F_7\le1.623576155885$,
  $U_8=\sqrt{12-6\sqrt2}$, $U_{10}=\sqrt{34-14\sqrt5}$ and
  $U_{12}=\sqrt{44-24\sqrt3}$. All three overlap endpoints are attained.
  At these orders $F<U<2=T$, both density infima equal two and all five
  thresholds are algebraic. At eight and twelve, closed active orbits
  and infinite strict orbits have closure the active core for
  $U<r\le2$. Core density at $U$ remains open at both orders.
  At ten, $\varphi U_{10}=T_5$. The closed orbit
  of every active seed is dense in the active core for $r\ge U_{10}$,
  with closed-union density at two. At the scaled threshold the decagonal
  graph has exact additive-coset components, and the disk action has an
  exact affine-frame criterion. Any missed finite infimum of the
  prescribed affine motion cost must lie in $[F_{10},U_{10})$.
  The exact $U_9$ and $U_{11}$ remain open. The exact $F_7$ and its
  algebraicity remain open.
  [Small-order review](../proofs/referee-report-supercritical-small-orders.md) ·
  [Tenfold overlap review](../proofs/referee-report-supercritical-ten-cover.md) ·
  [Golden graph and frames review](../proofs/referee-report-supercritical-golden.md)
- **Tenfold affine returns.** Exactly six disjoint dense closed orbits
  in the active core have nonidentity return slopes for $r\ge U_{10}$,
  of orders $10,2,2,2,5,5$. At a site active at some $U_{10}\le s<r$,
  strict loops give the same slopes. A path-independent germ has Taylor
  support in multiples of the return order. At two, the two centres are
  the only open-union sites lacking strict point density. Each centre
  has all ten strict return slopes. Strict density at $U_{10}$ remains open.
  [Classification](../proofs/walls-golden-isotropy.md) ·
  [Independent review](../proofs/referee-report-walls-golden-isotropy.md)
- **Fivefold approximation cost.** For $r\ge\sqrt{24-11\varphi}$ and
  $0<\varepsilon\le1/4$, the least signed word length $m$ from zero to
  the open $\varepsilon$-ball about $1/4$ satisfies
  $1/36\le\varepsilon m\le44\sqrt5$. An odd algebraic norm gives the
  lower bound at every radius. Four exact seed words yield the upper
  bound for every pair on $[-(3\varphi-4),3\varphi-4]$ and work at the
  certified radius itself. Two independent step directions are a lead
  for quantitative planar coverage above the first-infinite-orbit radius.
  [Cost proof](../proofs/walls-golden-cost.md) ·
  [Independent review](../proofs/referee-report-walls-golden-cost.md)
- **Dynamics and codes.** Compare mixed-order constants, test core density
  at $U$ in other orders, and connect continuation and suspensions with finite-resolution recovery.
  [Radius questions](../supercritical-radii.md#open-questions) · [Code questions](../proofs/walls-next.md)
- **Smooth twists.** Every forward orbit is dense for two continuous turn
  profiles that are injective at positive radii and of magnitude strictly
  between zero and a half turn there. Both logistic profiles are included,
  with independent signs, orders, radii and widths. Test the escape law
  near finite hard orbits and the growth of the finite readout budget.
  [Smooth twists](../smoothing.md) · [Research questions](research-map.md#8-smoothly-varying-rotations-and-singular-limits)
- **Algebraicity.** Prove or refute algebraicity of all thresholds, including
  relative algebraicity in normalized input parameters.
  [Algebraicity](research-map.md#9-algebraicity-of-critical-radii) · [Research cycle](research-map.md#research-cycle)
