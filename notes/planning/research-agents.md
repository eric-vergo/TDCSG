# Routing two-disk research

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The [twelve roles](../../.codex/agents/) comprise nine active specialists,
two reserve specialists and one generalist. The coordinator chooses the
model for each assignment and owns dispatch, integration and publication.
Keep the direction numbers stable across papers, reviews and launch records.
The [mathematics review](../mathematics-review.md) describes the results
through the ten-direction checkpoint and the separate local checks.

**Work in Lean first.** After targeted reading, state the question on the
actual definitions, check the hypotheses are realizable and test
counterexamples before attempting a proof. Review the built artifact
before reading its report.

## Step 0. Generalist assignments

Run the [tile foundation](physics-directions.md#step-0-what-counts-as-the-same-tile)
once before launching the specialist rotation. Assign the rhomb placements,
markings, disk action and quantum readout to `tdcsg_generalist` agents.
Queue work within the usual model limits. The coordinator integrates
the public imports. Give a generalist who wrote none of the proofs the
definitions and the build target first. Require fresh examples, including
a loss of information, before sharing the report. Record each new launch
under the generalist role, with reviews counted separately. None takes
a turn. Reuse the checked interface in later cycles.

## Choose a role

Use the [questions after the experiments](physics-directions.md) for the
controls and [proof index](#proof-index) for supporting results. Give each
active direction one turn per authorized cycle.

| ID | Active specialist | Decisive test |
|---|---|---|
| 1 | [tdcsg_quasicrystals](../../.codex/agents/tdcsg_quasicrystals.toml) | At fixed displacement and transport, test arrival cost or markings on the pairs that defeat finite disk queries. Supply geometry to 11. |
| 2 | [tdcsg_boundary](../../.codex/agents/tdcsg_boundary.toml) | Recover registration and radius from a noisy or erased crop. Find the least extra occurrence record that detects zero-frequency exceptions. |
| 3 | [tdcsg_tensors](../../.codex/agents/tdcsg_tensors.toml) | Identify the supplied coordinates and labels. Test simultaneous rank recovery on actual disk cuts against a crossing-cut obstruction. |
| 4 | [tdcsg_quantum](../../.codex/agents/tdcsg_quantum.toml) | Specify the loss channel, decoder and capacity for one fixed encoder. Test coherence as well as diagonal probabilities on the families from 11. |
| 7 | [tdcsg_spectra](../../.codex/agents/tdcsg_spectra.toml) | Extend the [uniform cubic estimate](../proofs/triangle-uniform.md) to larger masks. Separate fixed lattice support from positions varying with the weights. |
| 8 | [tdcsg_smoothing](../../.codex/agents/tdcsg_smoothing.toml) | Check how logarithmic separation depends on the rotation profile and compare separation with steering to prescribed targets. |
| 9 | [tdcsg_algebraicity](../../.codex/agents/tdcsg_algebraicity.toml) | Test a finite affine return certificate at the actual first radius, or obstruct it. Use seven and mixed orders to check the mechanism. |
| 10 | [tdcsg_continuation](../../.codex/agents/tdcsg_continuation.toml) | Bound the samples and precision needed to detect a branch or recover sparse Mahler data. Construct blind sampling patterns. |
| 11 | [tdcsg_tiling_qecc](../../.codex/agents/tdcsg_tiling_qecc.toml) | Construct tiling-derived quantum codes or prove an obstruction. Compare orders, bounded defects and connected versus scattered erasures at matched resources. |

**Targeted consultation and independent review only.** Both reserve roles
may review another author's work. Neither gets a turn or reactivates
automatically. Assign a specific mathematical question under the named owner.

- **5** [tdcsg_holography](../../.codex/agents/tdcsg_holography.toml) assists
  3 on geometry from specified observables and 4 on complementary regions
  and recoverable operator algebras.
- **6** [tdcsg_spin](../../.codex/agents/tdcsg_spin.toml) assists 4 on spin,
  fermions and parity constraints and 8 on mixing and dynamics.

[tdcsg_generalist](../../.codex/agents/tdcsg_generalist.toml) handles
foundations, cross-topic work, synthesis and independent review outside
the specialist rotation.

### A shared fivefold test

Use the [support bound](../../TDCSG/Tiling/Shatter.lean) for the
[tiling comparison](physics-directions.md#11-which-erasures-can-a-tiling-code-survive).
For a nontrivial exact quantum code supported on binary rows $F$,
$d\le\operatorname{VCdim}(F)$, where $d$ is the smallest size
of an uncorrectable known erasure. For fixed internal addresses and
common $r\ge 2\sqrt{4-\sqrt5}$, the [fivefold chart bound](../proofs/two-disk-patterns.md)
gives at most 249 patterns on any eight sites, including boundary ties.
Consequently $d\le7$. Test which distances a single orbit realizes.

Pair the bound with a concrete code or obstruction on the same support.
Hold the encoder and loss budget fixed and compare connected
spatial losses with scattered ones. A bound on arbitrary erasures alone
leaves the connected case open. Direction 1 supplies legal geometry and
transport, 11 the support family and erasure shapes, and 4 the channel,
decoder and capacity checks. Keep lattice and cut-and-project examples
separate. Use exterior motion as a control.

## Start and refresh

In a fresh trusted project session with a role selector, request a role by
name, for example “Use tdcsg_algebraicity to review the split-chord
hypotheses.” Select its name as the agent type and choose the model
separately. See the [subagent configuration guide](https://learn.chatgpt.com/docs/agent-configuration/subagents).
If the launcher lacks a role selector, pass the entire `developer_instructions`
field as the brief or direct the assignee to read that exact TOML before
starting. Give the question, allowed paths, expected evidence and whether
the assignment is authorship or independent review.

Every role begins from the assigned checkout and consults
`notes/planning/research-brief.md`, `notes/planning/research-map.md` and `notes/planning/agent-ledger.md`
when present. Keep all three local and untracked. Use the
actual Lean definitions and declarations even when the local notes are
absent. After gathering targeted context, stage compact, nonvacuous
statements on those definitions in Lean. Test examples, counterexamples
and finite certificates there, then prove and build. Check fresh
downstream examples through public imports and inspect axioms before
writing a short article or report that names the verified declarations
and any remaining gaps. Use Mathlib style and project attribution.
Use no `sorry`, `native_decide` or new axioms. Check the literature and
prove required external results in Lean. Distinguish checked declarations,
written arguments, executable evidence and proposals.

An independent reviewer starts with the actual definitions, theorem types,
hypotheses and proofs. Rebuild and run fresh downstream checks before
consulting the report. When a result changes a role's scope, refresh its
versioned briefing and affected cross-references. Check TOML parsing,
role names and links, then have another agent test discovery and an
assignment against the actual project.

For a cross-topic example, use the [one-flag construction](../proofs/physics-pulse.md)
and its [independent review](../proofs/referee-report-pulse.md). The generalist
checks the literal disk placements and delay reference. The spectra and
continuation roles can then check how the measured coefficients enter
the signed interpolation, periodic germ and two Mellin evaluations.

## Synthesize across tracks

For each turn record an incoming idea, an outgoing idea, the remaining
obstacle and a test. Have `tdcsg_generalist` compare three questions.
Use the [finite observations](../../scripts/walls/StarMeter.lean) and
[direct examples](../../scripts/continuation/Resolution.lean) to separate
the data available to the observer from the cost of producing them.

- **Arithmetic dimension.** A rational principal reading fixes prime
  support. Compare the residue counts at fixed level, fixed reading and
  fixed field degree in [the arithmetic tests](../proofs/separation-synthesis.md#the-level-the-field-and-the-residue-count).
  Orders five and twelve both have endpoint
  exponent two. The golden mechanical slope belongs to the rotation
  field at five only. Compare field membership in §9, supported torsion
  in §3 and the norm gap in §10. State the arithmetic data each test
  needs. [Arithmetic comparison](../proofs/transport-synthesis.md#arithmetic-and-the-resources-counted)
- **Resource costs.** Compare the cost of moving all probes with one word
  per target assignment with the shared-registration cost in §7 and the two
  cuts of one encoder in §4. Count signed blocks, probes, acquisitions
  and logical dimensions separately. [Common-word bounds](../proofs/registered-synthesis.md#how-many-targets-can-one-word-serve)
- **Symbolic reconstruction.** Compare the marked keys and full bare
  words in §1 with the pooled outputs studied under 4 with 5. In §§2 and 8 compare a
  histogram, an ordered list of survivors and a list with some tick
  indices known. Specify which permutation acts, what is observed and
  whether the receiver can undo it. Compare 11's spatial erasures with
  4's loss of selected registers at the same cost. [Fivefold comparison](../proofs/transport-synthesis.md#information-lost-in-a-fivefold-crop)

## Count launches and close a cycle

Count each launch once under its primary role, including interrupted
work. Follow-ups and secondary briefs add no runs. Record completions,
unfinished work and independent checks separately. Keep the historical
counts and IDs. Among active directions still due a turn, choose the
fewest lifetime research launches, breaking ties by direction number.
Reviews, reserve consultations and generalist work never consume turns.

After all nine turns, complete synthesis, independent review and the
user check-in. An active goal repeats unless the user names a stopping
cycle. At that boundary stop after the check-in, before drafting another
assignment, rolling over the ledger or launching agents. A paused goal
resumes only on the user's instruction.

## Example handoff

Have 1 supply a registered finite window with the rim convention and
paths for neighboring sites. Ask 11 for normalized logical states,
the allowed losses and a matched control. Ask 4 to recover a logical
off-diagonal matrix unit after each allowed loss or exhibit leakage.
A fresh reviewer should replay the checks through public imports and try
a scattered loss of equal size. Consult 5 under 4 only if a specific
question about the surviving algebra remains.

## Proof index

**Timing information.** With independent phases, the [maximum row
criterion](../proofs/tap-domino.md) fixes the tap pattern at the first
two possible denominators. For smooth rotations compare the
[unknown position](../proofs/rim-deletion.md) of a missing reading
with a [hidden start](../proofs/rim-shift.md). Require every rotation of
the intact record to be legal before applying the
[closed upper bound](../proofs/rim-shift-upper.md). The
[centered construction](../proofs/rim-centered.md) realizes its order
of growth at both calibrated resolutions.

**Fixed translation patterns.** For a [sparse integer pattern](../proofs/sparse-power.md)
the number of distinct positions is the least natural power uniform
over weights, offsets and nonzero steps. The constant can depend
on the pattern. For a fixed nonzero polynomial the answer is one
plus the highest multiplicity of a unit-circle root, with multiplicity
zero if there are none. Compare the
[finite counterexamples](../proofs/sparse-power-lower.md) with the
[uniform three-site result](../proofs/triangle-uniform.md) before
drawing conclusions about arbitrary placements.

**Exact identification and stability.** For the [base-512 samples](../proofs/phase-stability.md)
test whether the data meet four residues modulo nine. With at least
ten of the 24 specified positions retained and their indices known,
this is exactly the Lipschitz recovery criterion.
Exact recovery over the specified number field is possible even
when every decoder is discontinuous. In the [rank experiment](../proofs/adaptive-profile.md)
separate recovery of a labelled profile from identifying one of
its hidden terms. Compare the exchanged strip with a six-bit placement
where the next query depends on the observed ranks.

**Affine clearance.** Keep site injectivity, endpoint clearance and
the support of the encoder explicit. For $k\ge2$ the strict bound
$\epsilon<R\sin(\pi/(4k))$ holds at every width in a disk of radius $R$.
A dense supply of sites gives every positive clearance below that
bound at width $2k$. Compare an infinite set with a dense set before
applying the construction to an orbit. [Clearance law](../proofs/clearance-lower.md)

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

For arbitrary site sets, [the exact criterion](../proofs/censored-sweep.md)
is infinitely many points outside each affine line. At five above onset
this still holds on any central ball of positive radius in an infinite
orbit after removing a nowhere dense set. Even the golden and integer
controls can survive on a single line where no qubit fits. For [paths avoiding the censor](../proofs/prefix-safe.md),
one anchor per width suffices. Holding the anchor fixed changes
the answer. A [closed union of lines](../proofs/thin-wall.md)
forces every component of a prescribed orbit to be finite
while still allowing arbitrarily large finite banks. Keep the
quantifiers over orbits, anchors, widths and walls explicit.
For [closed sets of zero length](../proofs/line-safe.md), or of
empty interior in the five projected coordinates, one anchor
arbitrarily near zero suffices for every crop and dimension.
Its component closure contains the common accumulation set.

For [whole surviving components](../proofs/wall-capacity.md) at common
order at least three, infinitude is equivalent to unbounded
one-erasure dimension. At five take the infimum of the lengths of closed walls that
force each component of one prescribed infinite orbit to have
bounded dimension. This cost grows quadratically at large radii.
The [lower estimate](../proofs/wall-lower.md) uses translated copies
of the critical chord. The [upper estimate](../proofs/wall-price.md)
uses the golden integer coordinates, a finite set of exits per
anchor and a controlled collection of limiting lines. Seek a
rate near onset. Above onset every closed wall of finite length
leaves arbitrarily large components on an infinite orbit. For
random deletions without a length constraint, relate a uniform
size bound to the maximum deletion probability at any site.

The [length synthesis](../proofs/precision-synthesis.md) proves a
uniform cost estimate for any prescribed countable family.
An infinite-orbit subfamily of Hausdorff dimension greater
than one forces infinite cost. [The joint test](../../scripts/walls/PrecisionSynthesis.lean)
allows an arbitrary finite rank request and a calibrated
clearance request in one surviving finite component. The same
placement realizes the rank and tap table. The clearance
placement can differ. Compare [the translated chord](../proofs/precision-plate.md)
with these tests.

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

The [grid construction](../proofs/growth-grid.md) uses a single seed at
zero. For orders at least two with least common multiple at least
three, $r\ge16N+20$ gives dimension $k\ge2$ at width $2k$ if
$16k\le N^2$. The [crystallographic bound](../proofs/growth-upper.md)
$k\le25(1+r)^2/3$ at $r\ge0$ allows any seed and any width.
With [two half turns](../proofs/growth-half.md) a seed carries
dimension $k\ge2$ exactly for $r>8k-2$, with the seed allowed to
vary. The [growth classification](../proofs/growth-synthesis.md)
holds for every fixed nonreal seed as well. Two half turns on a
real seed cannot carry a qubit. At noncrystallographic least common
multiple every fixed seed is eventually infinite. The radius in
that statement can depend on the seed. Price cut precision before
comparing growth across orders.

For $n\ge3$ noncrystallographic, [the half-turn reduction](../../TDCSG/Tensor/CapacitySynthesisMixed.lean)
gives $R_{2,n}=R_{n,2}=2R_{n,n}$. For a half-turn radius $h\ge0$
and other radius $2s$, the group is infinite exactly when the
equal-order group at $s$ is infinite if $4s^2\le h^2+4$.
The forward implication holds at every $h$. The reverse lift uses
the two signs at switches in the overlap. At every positive common
radius some seeds still have finite orbits. In the [unequal window](../proofs/half-window.md)
for $(2,n)$ with $n\ge5$, every orbit has at most $n(1+32n^2)$
points when $h\le2\sin(2\pi/n)$, at any other radius. Finiteness
persists through a strictly larger window. With the half radius
free, the least other radius for group infinitude is $2R_{n,n}$
for admissible $(n,n)$. When the other radius is free,
[finite affine tests](../proofs/finite-window.md) give a strictly
enlarged algebraic endpoint for the half turn. For arbitrary
noncrystallographic pairs with both orders at least two, increasing
the required frame count gives a sequence of algebraic lower bounds.
The limit is attained at right radius two more than the left one.
Every finite stage misses the limit. Seek a rate or a separate
upper certificate.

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
exhibited decoders. [Arbitrary finite references](../proofs/spin-reference.md)
preserve the sharp fidelity guarantee. The optimal binary probability
gap is $(2-\sqrt3)/4$ and the optimal full diamond norm in the dual
formulation is $(2-\sqrt3)/2$. With a [hidden loss](../proofs/hidden-spin.md)
the same guarantees hold in cyclic order after rephasing both
columns to a common character. A middle loss reverses the order
in the increasing convention. For that encoder the sharp fidelity
then drops to $1/2$. Optimize increasing order over all encoders
and bound the extra information needed to restore the cyclic score.
The [four-qubit identities](../proofs/spin-quartic.md) distinguish the
two orders by one determinant sign. Derive the hypotheses of
`no_common_ratio` from decoder equality or exhibit a counterexample.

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
twelve rows. With a reduced rational slope $p/q$ between zero and
one, [positive integer sector lengths](../proofs/arc-grid.md) must
sum to $q$, with column sums $p$. The minimum span of the two
taps for a square is $n$ at $2/(2n+1)$ for $n\ge2$, with
independent phases. Test the span under a fixed phase order.

On the smooth two-sided rim at common order
$n>0$ with $0<h\le10^{-4}$ the
strict count at $3h/4$ for $m>0$ known times in $c$ runs is
$8^c7^{m-c}$. At $h/8$ it is $2^c9^m$. With one [unknown deletion](../proofs/rim-deletion.md)
from $m+1$ consecutive observations the corresponding maxima have
order $7^m/(m+1)$ and $9^m/(m+1)$. Test two omissions and
the sharp scale endpoints. The [independent
tests](../proofs/referee-report-arc-rim.md) separate phase ordering,
prescribed slope and sensitivity to the incoming turn.

For 7 and 10 compare [sharp peak stability](../proofs/triangle-filter.md)
with [exact sample recovery](../proofs/sample-distance.md). For three fixed
magnitudes forming a strict triangle the sharp residual exponent at
unit mass rises from $1/2$ uniformly over placements with two or more
distinct sites to $2/3$ for each mask with independent integer addresses.
When magnitudes can vary the [least uniform power](../proofs/triangle-uniform.md)
on three distinct taps is three. At fixed positions a quadratic
bound uniform in the weights [requires and follows from](../proofs/triangle-dependent.md)
integer independence of the two displacements. For four taps compare
powers four through six. Test how short relations affect stability.
At base 512 and degree at most eight over $\mathbb Q(\zeta_3)$ with
zero constant term, the 24 samples have distance twelve. Any thirteen
suffice, and [five unknown replacements](../proofs/referee-report-filter-sample.md)
are correctable in the sense of uniqueness. Six can be ambiguous.
The [two entire classes](../proofs/phase-distance.md) are the only
ambiguous sets of twelve. Any ten meeting both classes recover
the polynomial over this field. One such set has an inverse
discontinuous at zero. Formalize the four-row stability criterion
and test bounds on the heights of the coefficients.

At width five the [rank measurements](../proofs/rank-gaps.md) separate a
fixed unknown term in four reads on some stable menus and five on
others. A [single menu](../proofs/referee-report-rank-code.md) attains
four while protecting a qubit active at all five bits against each
known singleton erasure. [Every binary switch walk](../proofs/switch-code.md)
supporting logical dimension $k\ge3$ needs at least $2k$ bits.
At width $2k$ with $k\ge2$, [protecting dimension $k$](../proofs/rank-qutrit.md)
requires at least $2k$ labelled ranks to resolve an arbitrary hidden
word by measurements chosen in advance. Complete walks attain that
cost. At any width, [every line](../proofs/off-line.md) misses at least
$4k-2$ sites of the code. A strip two lattice rows high attains
equality. In the [same strip](../proofs/strip-labels.md), exchanging
$d$ designated pairs of positive endpoints in both halves preserves
all optimal encoders. The $4^k$ possible hidden words then give
$3^d4^{k-d}$ labelled rank profiles. Exactly $2k-d$ fixed queries
suffice to determine a profile. Test adaptation and one bit of slack.

For 1, 2, 3, 4 and 11 use the [switch correspondence](../proofs/switch-synthesis.md).
At the [first switch from zero](../proofs/finite-switch.md) counting sites
permits 17 copies. Every walk fits through width 13 with centered
cuts, or 16 with [independent offsets](../proofs/movable-cut.md). At
width 17 a retraced walk gives 18 distinct readings and the
[ray obstruction](../proofs/movable-cut-bound.md) excludes 34.
The [paired figure](../proofs/switch-plate.md) fixes all 16
sites and varies the grouping. Check [mechanical sampling](../proofs/star-table.md),
[logical dimension](../proofs/star-capacity.md) and [distance](../proofs/referee-report-star.md)
separately. For a new experiment identify who supplies the labels.
See the [integrated tests](../proofs/referee-report-switch-synthesis.md).

For 1 and 4 compare [two tests on fivefold data](../proofs/referee-report-loss.md).
One
[returning experiment](../proofs/joint-probe.md) can identify finitely
many candidates and evaluate a supplied relation on the results.
The [known-site Bell decoder](../proofs/golden-bell.md) preserves
logical coherences up to a computed multiplier for one family of
consecutive records. Neither procedure specifies which candidate
pairs should count as tiles.

For 8 and 9 test [what survives sampling a path](../proofs/referee-report-paths.md). The
[finite-resolution count](../proofs/rim-resolution.md) needs an incoming
mark. The [cubic itinerary](../proofs/cubic-itinerary.md) has displacement
rank three on every infinite subsequence of marks. Varying a trajectory
and taking a subsequence of one trajectory give different tests.

For 2 and 7 see [independent sensor checks](../proofs/referee-report-sensors.md).
Reordering the same distinct rows can prevent a fivefold installation.
For a right isosceles triple of tap magnitudes, allowing every tap
to coincide can hide a unit signal completely.

For 3, 10 and 11 ask which choices can be lost. The [cut bound](../proofs/cut-discrepancy.md)
allows the tensor term to depend on the placement. The [encoder
classification](../proofs/pattern-rigidity.md) fixes the dictionary and
requires every single-site loss. The [sampling theorem](../proofs/mahler-distance.md)
allows an adversary to replace entire tuples. The [independent
review](../proofs/referee-report-menus.md) combines deletions with replacements
and tests the quantifiers in the geometric and quantum statements.

For 2, 3, 4 and 11 compare [four realizations of the table](../proofs/cut-synthesis.md),
[rank guarantees](../proofs/cut-synthesis-rank.md) and the [five-site
experiment](../proofs/capacity-plate.md). Check the allowed partitions
and the input dictionary before transferring a bound. The [independent
tests](../proofs/referee-report-cut-synthesis.md) include the paired figure.

For 1 and 4 use the [record checks](../proofs/referee-report-records.md).
The [arrival probes](../proofs/swap-transcript.md) can return every point
to its starting site after learning which candidate was presented.
At fivefold radius $5/2$, a test halting at the midpoint still admits
competitors of unbounded arrival cost.
The [golden encoder](../proofs/golden-leak.md) hides the logical phase
from each individual bit and exhibits an exact change between failure
and recovery at a specified site index.

For 8 and 9 the [itinerary checks](../proofs/referee-report-itineraries.md)
give a least physical period four, entropy under reflected rotation and
a legal sevenfold cycle from a site admitting infinitely many returns.
Keep the forward survivor distinct from the two-sided layer. Test which
sequences pass every cut in a proposed interval cover.

For 2 and 7 the [scale checks](../proofs/referee-report-scales.md)
test packet contact, two-sided crop bounds, a sharp primitive
estimate and the effect of changing a single weight. The quadratic
estimate uses a uniform residual on the entire plane.

For 11, 10 and 3 the [dimension checks](../proofs/referee-report-dimensions.md)
test [exact code capacity](../proofs/pattern-capacity.md),
[recovery from conjugate phases](../proofs/mahler-field.md) and
[a separating sequence of ranks](../proofs/separated-masks.md).
Compare the supplied column order with a physical metric, a complete
progression with its finite sample, and labelled partitions with
unrestricted cuts.

For 2, 4 and 11 use the [common table](../proofs/pattern-synthesis.md),
the [eight-row diagram](../proofs/sample-plate.md) and the
[independent checks](../proofs/referee-report-pattern-synthesis.md).
The [library](../proofs/pattern-synthesis-roots.txt) and
[script](../proofs/pattern-synthesis-scripts.txt) manifests name the
proofs for replay. Test whether a proposed transfer needs the time
order, a metric on sites or a state preparation in addition to the bits.

For 2, 7 and 8, [cost controls](../proofs/referee-report-costs.md)
check a full crop erasure, sharpness of a norm bound and a strict
gain at a common word budget. For 1, 4 and 9 see the [priced edge](../proofs/priced-edge.md),
the [quantitative loss](../proofs/factor-quantitative.md) and the
[interval translation criterion](../proofs/interval-trap.md). The
[independent tests](../../scripts/reviews/GeometryCostReview.lean) check the
least arrival cost, the same Bell test in every logical basis and
a mixed-order minimum. See the [review of all three](../proofs/referee-report-geometry-cost.md).

For 11, 3 and 10, start by fixing the allowed observations. The
[mechanical samples](../proofs/factor-leak.md) use one time list for
every encoded row. The [tensor powers](../proofs/crossing-power.md)
separate a shared line from independent decisions. In the
[Mahler criterion](../proofs/mahler-phase.md) changing the coefficient
field changes how many phase readings one row supplies. The
[shared review](../proofs/referee-report-samples.md) checks a single
eleven-return source, mixed masks and failure at a bad stride.

Use the [returning-word criterion](../proofs/registration-synthesis.md)
to distinguish certification member by member, uniform resolution
and exact recognition of one point. The [integrated review](../proofs/referee-report-registration-synthesis.md)
links the library and script manifests and gives replay commands.

For 1, use the [placed edge and its competitors](../proofs/walls-edge-transcripts.md).
The same transport word works for both pairs. To test a stronger
observer, specify which additional data it can read.

For 2, [adaptive search](../proofs/adaptive-rows.md) prices the whole
list separately from the reads on one path. The upper bound builds
a test realizing any interval of packet indices. For the common
table [a linear crop](../proofs/linear-crop.md) suffices, and the radius
lower bound even applies at just the centers. Use the [two switches
per column](../proofs/switch-table.md) to test other tables attaining
both counts. The classification at $2m$ packets with $m$ sites
assumes distinct rows and leaves the adaptive depth open.

For 2, 4 and 11 compare the [count for every offset](../proofs/two-disk-patterns.md)
with [eight selected readings in one orbit](../proofs/one-chart-code.md).
Also test [physical shifts](../proofs/physical-support.md) at one common
radius. An unbounded number of distinct copies needs arbitrarily
small spacings. The [physical checks](../proofs/referee-report-physical-support.md)
give unbounded separating depth. The [plate review](../proofs/referee-report-edge-plate.md)
tests both a four-site success and a four-site failure.
Test word cost and resolution together.
For 7, 8 and 9 compare the [power in a peak bound](../proofs/three-translation-bound.md),
the [length of a common word](../proofs/smoothing-shared-cost.md) and the
[signed blocks per chord step](../proofs/critical-mixed-chord.md).
These are three different resources.

For 11, 3 and 10 compare [which readings suffice](../proofs/support-menu.md).
The six-site example supplies the marks. The crossing tensor uses actual
orbits. The residue test needs rational coefficients. Check this distinction
before transferring any of the three conclusions.

For Step 0 see [tile geometry and readout](../proofs/tiling-foundation.md),
the [public imports](../../TDCSG/Tiling.lean), [paired plate](../figures/tiling/tiling-foundation.svg)
and [independent checks](../proofs/referee-report-tiling-foundation.md).
Use the existing foundation when resuming. Recheck affected examples
after a change in the representation or in Mathlib.

<details>
<summary>Results and open comparisons by direction, including reserve expertise</summary>

Start with [which observations preserve the distinction](../proofs/correlation-synthesis.md),
[what returns with a germ](../proofs/window-synthesis.md),
the [fivefold inverse problem](../proofs/inverse-synthesis.md)
and [what an early tie reveals](../proofs/resolution-synthesis.md).
Compare [which disk records separate two explanations](../proofs/separation-synthesis.md),
the [transport synthesis](../proofs/transport-synthesis.md)
and the [tests on ordered records](../proofs/observation-synthesis.md).
Check the local map and ledger before assigning a test. Refresh the
relevant role whenever a result changes the next question. Check both
its opening assignment and older passages that discuss the same claim.

1. **Quasicrystals.** [A fivefold orbit carries both Penrose crops](../proofs/walls-penrose-transport.md)
   exactly when it is infinite and the radius exceeds the first
   critical radius. The [complete orbit](../proofs/walls-star-model.md)
   yields five aperiodic Meyer sets in the internal plane. Each
   chart is repetitive exactly when its contacts can move together
   to strict inequality. [Exceptional radii](../proofs/walls-star-exception.md)
   are countable and dense. [A unique triangle](../proofs/walls-star-triangle.md)
   can be invisible to all pairs. [At a fixed radius](../../TDCSG/Walls/StarExceptionalOrbit.lean)
   only finitely many orbits fail and one hit from a finite
   dictionary identifies such an orbit. [At four](../../TDCSG/Walls/StarExceptionalOrbitFour.lean)
   the orbit of $5$ is the only exception. [Patch frequencies](../proofs/walls-patch-frequency.md)
   miss this distinction even with prescribed absences. The
   support of the calibrated pair frequencies still determines
   the radius above the first threshold. Quantify convergence
   and test the smallest positive pair frequencies. Classify other radii,
   bound witness size across radii and check vertices alone at
   criticality. Compare the price for actual edges with the price
   for their full lenses at one scale. The [all-shift minimum](../proofs/walls-midpoint-lens.md)
   is attained even at a critical centre.
   [One word per side vector](../../TDCSG/Continuation/SeparationSynthesisPin.lean)
   works across the perturbation ball, even for competing pairs.
   Compare the minimum cost and attainable spin at the same displacement
   on and off an edge, using [local motion](../proofs/walls-target-edges.md)
   and [selective idles](../proofs/walls-active-trap.md) as controls.
2. **Boundary.** [Fivefold cuts are exact](../proofs/walls-cut-descent.md).
   For every cutoff above the first radius a single finite list
   detects all infinite orbits at every larger radius.
   [Their accumulation sets agree](../../TDCSG/Walls/CutDescentLimits.lean).
   [One width or diameter](../proofs/walls-orbit-meter.md) determines
   the common radius of any infinite fivefold orbit, including at
   criticality. In one [internal chart](../../TDCSG/Walls/StarMeter.lean)
   all squared distances determine the radius. A noisy crop gives
   a reciprocal bound when the ruler is fixed. Above criticality,
   [one translated chart](../proofs/walls-orbit-row.md) recovers the
   physical orbit and radius when the surviving region contains
   arbitrarily large disks. [Two indexed charts](../../TDCSG/Continuation/ReturnGermLimitFive.lean)
   can identify an exact affine motion with a prescribed slope.
   Check the common erasure after translation and both thresholds.
   With [one large noisy crop](../proofs/walls-chart-margin.md),
   inclusion from the larger to the smaller radius gives one
   exact registration near the proposed shift and bounds the
   radius gap plus offset error by $C/N$. Keep both radii in
   a compact interval above the threshold. At four, variations
   on the scale $1/N^2$ can preserve all five exact crops.
   Resolve the rate gap. Seek quantitative bounds on separating
   menus, recovery at criticality, recovery without calibration and
   word-depth bounds for finite physical sample coverage.
   Seek isolated seeds, prove their algebraicity
   and bound the depth. Decide affine attainment at the first
   radius. At the tenfold overlap threshold [52 sites](../proofs/walls-cut-descent-ten.md)
   are necessary. Test sufficiency by separating the axial orbit
   from the open triangles. For [one missing tick](../proofs/walls-three-edges.md)
   compare adjacent periods and four/eight at cutoffs above ten.
3. **Tensors.** A [rational exponential matrix](../proofs/physics-exponential-gram.md)
   on distinct points of $[-1,1]$ has at most $56p$ rows when
   $D,e^T\le 2^p$, for a common denominator $D$ and $T>0$.
   Independent real lists of lengths three and two force an irrational
   entry. For algebraic entries, bound the height of nonzero column
   sums using the [Mahler inequalities](../../TDCSG/Continuation/MahlerHeight.lean).
   At order 49, [three gaps](../proofs/physics-mixture-recovery.md)
   recover the unordered nonzero weights across two calibrated tables.
   At zero total, [all gaps through degree 17](../proofs/physics-single-repeat.md)
   read a multiple of the same $K$. At $K=-192$ the [two primitive
   systems](../proofs/physics-repeat-fibre.md) are excluded by Darmon
   and Merel. Lean proves the reduction and the conditional cost.
   Seek a direct proof using the extra norm equation. At another
   **nonzero** value of $K$, two different unordered triples would
   need 18 entries to distinguish them. At zero a missing colour
   leaves no graph gap at any degree.
   Compare exact mixed entries with
   the [coloured query
   threshold](../proofs/physics-anonymous-graph.md). At order 121 test
   degrees 18 to 21.
4. **Quantum.** The [area decoder](../proofs/physics-site-decoder.md)
   corrects copying any one occupation bit. The [coherent receiver](../../scripts/reviews/SiteWindowReview.lean)
   uses the measure on surviving rows induced by area. Test the
   channel obtained by discarding spatial factors. For arbitrary
   qubits on finitely many distinct radii above the fivefold
   threshold, [two occupation bits](../proofs/physics-lens-projector.md)
   allow arbitrarily high conditional confidence for some fixed
   orthogonal pair of inputs. The joint hit alone suffices.
   [All joint hit probabilities can be small](../../scripts/physics/LensProjector.lean)
   even at two fixed distinct radii. Seek bounds with geometric restrictions
   on the encoding. Test how much can be read about phase.
   Use the [sharp boundary](../../TDCSG/Physics/QutritPerfect.lean)
   for a qutrit in three qubits. Test $x+5y\ge(1+\sqrt5)/3$ by
   projecting the second qubit onto a ray and completing the resulting
   map to an isometry. Formalize the [one-column calculation](../proofs/referee-report-perfect.md#check-of-the-proposed-split-family)
   and try moving two columns together. Can both errors be positive
   at the joint minimum? On the [27 reflected rows](../proofs/physics-marker-tilt.md),
   the [best joint decoder](../proofs/physics-marker-optimum.md)
   gives an explicit score for every choice of both real amplitude
   pairs. The [joint optimum](../proofs/physics-mode-control.md)
   is unique in absolute amplitudes and the iteration converges
   from every unit start. Test whether one spare row can beat this
   minimum and whether the leading coefficient can change.
5. **Holography consultation for 3 and 4.** At most $n$ logical letters can have identical
   single-site occupation probabilities across $n$ sectors if their
   squared amplitudes have compact, separated essential supports in
   each sector. [The bound is attained](../proofs/physics-sector-bound.md)
   at distinct radii above the first fivefold threshold. With overlaps,
   equal diagonals alone allow two orthogonal vectors in one sector.
   Test full scalar compression when the amplitude direction has a
   limit near each extreme offset.
   A [finite occupation menu](../proofs/physics-observation-menu.md)
   realizes every measurement with a fixed number of outcomes and
   a fixed input dimension. The input isometry can change.
   [Two measurements](../../scripts/reviews/WindowReadoutReview.lean) share
   a private encoder of the specified product size exactly when
   they have a joint measurement. Extend this to arbitrary finite
   families and bound the minimum number of sectors needed.
   [Pure route markers](../proofs/physics-orbit-attainment.md)
   with nonzero overlap preserve the exact reflected maximum of nine.
   [Basis markers](../../scripts/reviews/OrbitFlagsReview.lean) restore ten on
   27 rows. Extend this to arbitrary orthonormal pairs and aligned
   tables. The [quadratic bounds](../proofs/physics-marker-rate.md)
   hold for all isometric encoders. [Joint decoding](../proofs/physics-marker-optimum.md)
   cannot improve on optimal marker discrimination with conditional
   correction in the two-mode family. Test a third adjustable
   column using reflection-fixed row four and a receiver rotation.
   Seek a sharp coefficient and an effective bound on the full crop.
6. **Spin consultation for 4 and 8.** On [two strict cycles with one joint](../proofs/physics-hinge-frames.md)
   the site permutation determines the spin transport up to signs.
   The [two-square correspondence](../../scripts/reviews/FramesCostReview.lean)
   transfers pair loops to a two-joint example. Each position action
   admits [1,024 lifts](../proofs/smoothing-square-extension.md) and
   there is no choice compatible with composition. On a [spanning
   tree of cycles](../proofs/physics-spin-section.md) with at least
   two cycles, any additional cycles are allowed. With [all permutations](../proofs/physics-spin-symmetric.md)
   on at least two sites, splitting requires exactly a proper
   even-length turn and either an odd-length turn or odd register
   size. With full symmetric positions, [all phase rows](../proofs/physics-phase-fibre.md)
   can be tested using ratios and an abelian subgroup of triples when
   there are at least five sites or a proper even turn. On five
   sites, reversing one of two overlapping four-cycles at fixed
   phase changes the possible rows above the identity while
   preserving splitting. Test normalization on four sites and
   which phase differences can occur on actual disk registers.
7. **Harmonic analysis and sparse recovery.** For a [weighted mask](../proofs/walls-mask-power.md)
   on $m$ distinct sites, the uniform power estimate has exponent
   $2^{m-1}$. No natural power below $m$ works for all masks.
   [Equally spaced taps](../review/inversion.md)
   attain exponent $m$. The [sharp constant one](../proofs/equal-walk.md)
   applies at power three to every finite dominant mask. For three
   equal magnitudes the [sharp power is two](../proofs/mask-variance.md)
   with a sufficient constant of 16. The [same power for magnitudes
   in ratio $1,1,\sqrt2$](../proofs/mask-right.md) uses a weighted walk.
   For [arbitrary strict triangles](../proofs/triangle-filter.md) the sharp
   natural power is two with constants depending on the angles.
   Seek a cubic bound uniform as the roots in the
   [geometric sums](../proofs/triangle-majorant.md) coalesce. Test a linear estimate
   for each individual chart at or above the necklace radius
   by choosing its outermost circular arc.
   The [full lift census](../../TDCSG/Physics/LiftCostCensus.lean)
   separates the two metrics. [The active-set test](../proofs/physics-lift-span.md)
   decides when one word spans every lift. On seven sites three
   shortest routes can be necessary. [Ten routes](../proofs/physics-route-spectrum.md)
   are necessary on nine sites. Assemble the general reflection
   construction in Lean and count surviving lifts at the individual
   turn minimum. Test which sparse registrations allow
   [doubling tick indices](../../scripts/smoothing/RegisteredPeriod.lean) by one word.
   Compare the physical cost with the arithmetic sign tests in §10.
   For the smooth action at positive rotation, compare the
   [two-sided fixed counts](../proofs/rim-trace.md) with arithmetic
   clocks. The count $9^m+1$ uses the physical word and layer.
   The [finite precision counts](../proofs/rim-resolution.md) use the
   imaginary side and two incident marks. Compare erasing an
   observation with losing just one of its marks.

8. **Quantitative simultaneous control.** The [exact phase test](../proofs/smoothing-tuple-torus.md)
   proves joint forward density for a fixed pair of logistic seeds.
   [Analytic continuation in the angle](../proofs/smoothing-sigmoid-poles.md)
   proves it for every finite list of distinct points on an irrational
   left circle, even when every common rotation leaves a resonance.
   [Unequal speeds](../proofs/smoothing-sigmoid-sweep.md) extend
   density to arbitrary distinct inputs given irrational access.
   [Irrational access](../proofs/smoothing-sigmoid-access.md) holds
   for every signed squared-radius logistic profile on the right of
   order at least two and nonzero width when the left turn satisfies
   the small continuous injective hypotheses. A single forward word
   approximates every prescribed finite list of destinations from
   distinct inputs to any given accuracy. Compare [the written compactification argument and
   the sequential obstruction](../review/dynamics.md#smoothing-and-simultaneous-control).
   Test quantitative control and the cubic profile. At forty ticks
   [twenty deletions](../../TDCSG/Smoothing/DriftTwoSharp.lean)
   first merge drift classes. Test other lengths, shared phases,
   open gates and how far the square correspondence in §6 persists
   under detuning.
9. **Algebraicity.** In [degree four](../proofs/critical-quartic-tracks.md)
   every irrational field slope in $(0,1)$ has placement infimum
   equal to the first radius. Test [attainment](../../TDCSG/CriticalRadius/SpellingReductionMinimum.lean)
   by bounding prefix conjugates. At orders 7, 9, 14 and 18
   [arbitrarily small integral pairs](../proofs/critical-cubic-rank.md)
   at one irrational field slope force a real cubic line.
   If an eligible slope has larger placement infimum, [loop factors](../proofs/critical-sturmian-scale.md)
   must have sixth power one uniformly just above the first
   radius. At seven a [scaled model](../../TDCSG/CriticalRadius/RotationCentresSeven.lean)
   gives infinitely many centres at $B=1.623576155884372$.
   At $B$ [exact spin returns](../proofs/critical-rotation-centres.md)
   give two signs and limiting returns give all fourteen phases.
   The [strict orbit of zero](../../scripts/continuation/StrictReturnEndpoint.lean)
   is infinite there. The [mixed word bound](../proofs/critical-word-margin.md)
   preserves all tests up to length $L$ and more than $L$ orbit
   points under seed and radius changes smaller in total than
   $1/(2\cdot10^{88}(L+1)^4)$ at this certificate. Seek a
   larger margin for the returns actually needed.
   At a fixed cyclotomic integer seed, [unbounded sizes below](../../scripts/critical-radius/WordMargin.lean)
   an algebraic candidate force a polynomial lower bound on
   the gap in terms of the finite orbit size. Test slow growth
   without assuming that infinitude at the endpoint implies
   unbounded sizes from below.
   Every larger radius admits all eligible slopes at zero.
   Test infinitely many centres in every enlargement of the
   unknown first radius, using the [two-word criterion](../../TDCSG/CriticalRadius/RotationCentres.lean),
   or prove an orientation by other means. Test a uniform positive
   displacement bound, keeping the slope fixed.
10. **Continuation.** [Three tests for affine germ transport](../holonomy.md#42-exact-loops-nearby-returns-and-one-analytic-function)
    separate at seven. Use [indexed fivefold charts](../../TDCSG/Continuation/ReturnGermLimitFive.lean)
    to read exact loop constraints. Test when limiting rotation
    factors can be recovered from incomplete observations, and
    determine how far finite Taylor tests work under degree bounds.
    [One rational weight](../proofs/holonomy-full-trace.md)
    recovers a row up to conjugation. A fixed pair of inequivalent
    rows has finitely many exceptional weights. Yet [arbitrarily many](../../TDCSG/Continuation/ExceptionalReading.lean)
    can be chosen together with two principal rows, even with prescribed
    initial tests and [equal field degrees](../proofs/holonomy-degree-balance.md).
    At the [unattained infimum](../proofs/holonomy-principal-floor.md)
    the series of powers of two equals the odd-index sum.
    [Near ties](../../TDCSG/Continuation/Resolution.lean) allow only
    one common residue count with opposite contact tests. The
    [least larger level](../proofs/continuation-price-floor.md)
    below $0.758652$ is the odd prime product through 47.
    Use [prime replacement](../../scripts/reviews/ResolutionReview.lean) through
    $19/25$. Bound the cost of shrinking the gap at every cutoff,
    and bound precision at rational weights. The
    [transcendental threshold](../../TDCSG/Continuation/MahlerValue.lean)
    recovers [all rows up to conjugation](../../scripts/continuation/MahlerValue.lean)
    with no uniform error tolerance.
    At a common **algebraic** input $0<x<1$, use rational polynomials
    vanishing at zero and one integer base $b\ge2$ throughout.
    [Exponent chains](../proofs/holonomy-mahler-chain.md) then decide
    algebraicity of the readings and compute their rational rank
    modulo algebraic numbers. [Consecutive residues](../proofs/holonomy-mahler-poles.md)
    recover this rank. A block as long as the number of nonzero terms
    detects every nonzero chain vector. The length is sharp across
    varying bases. Even indices alone can miss a pole at base four.
    For [positive stride $d$](../../TDCSG/Continuation/MahlerStrideRecovery.lean),
    every start works exactly when no prime $q\mid d$ makes $b$
    a $q$th power. At zero, [conjugation](../../TDCSG/Continuation/MahlerStride.lean)
    saves almost half the samples. Test unions of incomplete
    progressions and precision at bounded degree and height. Extend the
    [sparse return theorem](../../TDCSG/Continuation/MahlerValueSparse.lean)
    to nonzero constant terms and several readings.
    Test which complex character readings
    at finitely many points can be approximated at prime conductor.

11. **Tiling codes.** Compare the [finite burst code](../proofs/physics-code.md)
    with [spatial erasure](../review/information.md#what-transfers-from-quasicrystal-codes)
    and the [unfinished bounded-defect questions](../review/unfinished.md#can-a-monotile-hide-a-bounded-change).
    Check both full lost-pattern laws and cross terms.

### Other fivefold observations

The [directed differences](../../scripts/reviews/StarInverseReview.lean) miss a
unique triple. In contrast, [jumps on circular arcs](../proofs/walls-arc-tomography.md)
and [finite mask cancellation](../proofs/walls-mask-spectrum.md)
identify every absolutely summable complex mixture of distinct
translated charts above criticality from all single-site readings.
The [area model](../proofs/physics-diffuse-window.md) hides an entire
logical space from each such reading.

- **2 and 3.** Quantify finite separation. Compare the size of a
  menu with the physical and internal radii it requires. Separate
  positive atomic weights from a continuous profile in uniform norm.
- **4, with 5 available for consultation.** The [decoder criterion](../proofs/physics-site-decoder.md)
  handles a copied occupation bit. Compare simultaneous queries with
  geometric deletion. Bound the largest dimension hidden from each
  site when the occupied supports overlap. Compare a conclusive
  hit for one basis letter with high conditional confidence and
  with distinguishing a given basis by the whole record.
- **7.** For two distinct mask centres the optimal squared peak
  bound is mass times error. The [general power](../proofs/walls-mask-power.md)
  grows exponentially in mask size. Test whether the [sharp progression
  exponent](../../TDCSG/Walls/MaskProgression.lean) holds at arbitrary positions. Contrast individual
  coefficient bounds with total variation.
  [Parity on six translates](../proofs/walls-adaptive-readout.md)
  needs three fixed probes or two adaptive probes. Seek matching
  bounds for longer lists and for other decision rules.

</details>

<details>
<summary>Role files, proof guides and independent reports</summary>

| Project role | Supporting results and further reading |
| --- | --- |
| [tdcsg_generalist](../../.codex/agents/tdcsg_generalist.toml) | [Wall length and finite readouts](../proofs/precision-synthesis.md), [Shifted chords](../proofs/precision-plate.md), [What a tie near the first possible weight reveals](../proofs/resolution-synthesis.md), [Arithmetic and disk orders review](../proofs/referee-report-resolution.md), [Spin lifts and word costs review](../proofs/referee-report-spin-words.md), [Graph gaps and quantum recovery review](../proofs/referee-report-modes.md), [Fivefold limit and lens review](../proofs/referee-report-lenses.md), [Crossings, return words and simultaneous twists review](../proofs/referee-report-crossings.md), [Which disk records separate two explanations?](../proofs/separation-synthesis.md), [What a disk record determines](../proofs/opening-synthesis.md), [Records in order](../proofs/observation-synthesis.md), [Transport synthesis](../proofs/transport-synthesis.md), [Finite-phase surplus memory and frozen-key additions review](../proofs/referee-report-surplus-golden.md), [Slow resonance and active triple review](../proofs/referee-report-resonance-triples.md), [Simultaneous spin matching and cyclic sensor review](../proofs/referee-report-spin-sensor.md), [Pulse duration and table correlations review](../proofs/referee-report-pulse-hexagon.md), [Real character readings and exact reflected-loss memory review](../proofs/referee-report-thermal-loss.md), [Six-edge group table review](../proofs/referee-report-tetrahedron.md), [Frozen fivefold observer and parallel boundary review](../proofs/referee-report-golden-transfer.md), [Reduced switches, mixed triples and approximate memory review](../proofs/referee-report-triples-memory.md), [Anonymous stride recovery review](../proofs/referee-report-anonymous-stride.md), [Signed mixed-order spelling review](../proofs/referee-report-mixed-spelling.md), [Calibrated entries and spectrum matching review](../proofs/referee-report-entry-collision.md), [Real jets, hidden location and duration review](../proofs/referee-report-jet-location-duration.md), [Weighted cuts and collective memory rate review](../proofs/referee-report-weighted-orbit.md), [Collective memory and registered selection review](../proofs/referee-report-memory-registration.md), [Sevenfold palindromes and mixed frame review](../proofs/referee-report-restricted-cycle.md), [Spin registers, matrix integrals and outer entry review](../proofs/referee-report-spin-stride-entry.md), [Pulse duration and stride review](../proofs/referee-report-duration-stride.md), [Rational character rows and erasure decoder review](../proofs/referee-report-rational-zoom.md), [Finite preparations and local selection review](../proofs/referee-report-purity-local.md), [Signed caps and switch substitution review](../proofs/referee-report-cap-substitution.md), [Prime tensors, spin clocks and Mellin identities](../proofs/referee-report-prime-clock-spectrum.md), [Spin readings, spectra and calibrated tests](../proofs/referee-report-spin-blind-mark.md), synthesis, [Gaussian pair records and cyclic traces](../proofs/physics-heat-records.md), [heat record review](../proofs/referee-report-heat-records.md), [capacity and chord review](../proofs/referee-report-capacity-observer.md), [moving rates and planar rank review](../proofs/referee-report-crossover-rank.md), [thermal tensor, exterior spin and multiplication review](../proofs/referee-report-thermal-spin-spectrum.md), [thermal cover, memory and edge review](../proofs/referee-report-cover-memory-edge.md), [random first passage and moving boundaries](../proofs/smoothing-random-extremes.md), [six-site spin lifts](../proofs/smoothing-square-lift.md), [marked disk returns](../proofs/physics-marked-returns.md), [first exits and reciprocal clocks](../proofs/holonomy-exit-walk.md), [divisibility under refinement](../proofs/holonomy-exit-refinement.md), [eight-bin zero control](../proofs/holonomy-exit-zero.md), [radii](../supercritical-radii.md), [disk-word continuation costs](../algebraic-continuation.md), [affine and parameter holonomy](../holonomy.md), and [suspension clocks](../suspension.md) |
| [tdcsg_quasicrystals](../../.codex/agents/tdcsg_quasicrystals.toml) | [Safe paths](../proofs/prefix-safe.md), [Fragmenting an orbit](../proofs/thin-wall.md), [One anchor for all crops](../proofs/line-safe.md), [Capacity after cutting](../proofs/wall-capacity.md), [Length lower bound](../proofs/wall-lower.md), [Compact walls](../proofs/wall-price.md), [Uniform frequencies](../proofs/walls-patch-frequency.md), [The three-site obstruction](../proofs/walls-star-triangle.md), [Exceptional radii](../proofs/walls-star-exception.md), [Internal charts and repetition](../proofs/walls-star-model.md), [Exact lens prices](../proofs/walls-midpoint-lens.md), [Crops from every infinite orbit above criticality](../proofs/walls-penrose-transport.md), [Descent and common Penrose entry](../proofs/walls-golden-descent.md), [Selective idles](../proofs/walls-active-trap.md), [Shared local words](../proofs/walls-target-edges.md), [The 312-site tree](../proofs/walls-target-tree.md), [Local threshold and contact](../proofs/walls-pin-germ.md), [First arrivals](../proofs/walls-marker-annuli.md), [Held-out fivefold crops](../proofs/walls-marker-holdout.md), [Added ports on a frozen fivefold photograph](../proofs/walls-golden-additions.md), [Frozen finite phase and parallel ties](../proofs/walls-golden-transfer.md), [Registered phase selection and circular crop counts](../proofs/walls-golden-registration.md), [Local Penrose selection and residue marks](../proofs/walls-golden-local.md), [Fivefold and sevenfold chord tests](../proofs/walls-chord-observer.md), [Penrose selection](../proofs/walls-observer-penrose.md), [interior word depth and limiting bodies](../proofs/walls-depth-window.md), [zoom boundaries and tiling covers](../proofs/walls-zoom-boundary.md), [depth near criticality](../proofs/walls-zoom-scale.md), [full depth photos versus Penrose](../proofs/walls-golden-pair.md), [crop counts and edit costs](../proofs/walls-golden-crop.md), [pair frequencies and diffraction](../proofs/walls-golden-correlation.md), Fibonacci switch budgets, window ties, other orders and exterior walls |
| [tdcsg_boundary](../../.codex/agents/tdcsg_boundary.toml) | [Fivefold crossing and uniform tests](../proofs/walls-cut-descent.md), [Sharp finite cuts](../proofs/walls-finite-cut.md), [Three directed edges](../proofs/walls-three-edges.md), [Cutoff eight](../proofs/walls-deleted-threshold.md), [One unlocated loss at radius two](../proofs/walls-deleted-pulse.md), [Exact radius-two duration for every cutoff from eight](../proofs/walls-pulse-cutoff.md), [Finite crossover at radius two](../proofs/walls-edge-crossover.md), [Noisy period recovery and timing](../proofs/walls-pulse-duration.md), [Marked circular laws and translated flags](../proofs/walls-marked-mean.md), [Boundary tests](../proofs/physics-boundary.md), [fast-center recovery](../proofs/smoothing-edge-recovery.md), [returning scans](../proofs/walls-scan.md), [marked radial reconstruction](../proofs/physics-radial-scan.md), [two-list stability](../proofs/physics-gate-recovery.md), [square gate recovery](../proofs/physics-square-gate.md), [unknown exit width](../proofs/holonomy-scale-recovery.md), [sharp finite exit designs](../proofs/holonomy-width-design.md), graph transport, plane folding, [tenfold spin readout](../proofs/walls-ten-fold.md) and address costs |
| [tdcsg_tensors](../../.codex/agents/tdcsg_tensors.toml) | [Repeated rational weights](../proofs/physics-repeat-fibre.md), [Zero-total graph gaps](../proofs/physics-single-repeat.md), [Three calibrated gaps](../proofs/physics-mixture-recovery.md), [Which edge to repeat](../proofs/physics-fixed-edge.md), [Hidden labels and adaptive queries](../proofs/physics-anonymous-graph.md), [Signed detector](../proofs/physics-torsion-signed.md), [Graph minima and positive mixtures](../proofs/physics-torsion-graph.md), [Closed doubling chains and supported minor bounds](../proofs/physics-doubling-tensor.md), [Cube and fifth roots from shared states](../proofs/physics-hexagon-tensor.md), [Shared indices and hidden group tables](../proofs/physics-tetrahedron.md), [Stochastic entry collisions and paired gaps](../proofs/holonomy-entry-collision.md), [Stable images, ranks and stride spectra](../proofs/holonomy-stable-stride.md), [Prime Fourier cuts and sparse spectral tests](../proofs/physics-prime-tensor.md), Direction 3, [thermal detector degree](../proofs/holonomy-thermal-tensor.md), geometry from [shared indices](../continuation-tensors.md), [permutation wires](../orbit-tensors.md), [finite Taylor records](../proofs/tensor-taylor.md), [calibrated strip recovery](../proofs/tensor-strip-recovery.md), [annular Gram determinants](../proofs/tensor-annulus-gram.md), [simultaneous rank recovery on laminar cuts](../proofs/tensor-laminar.md), [field and grid bounds](../proofs/tensor-laminar-field.md), [permutation tests for two errors](../proofs/tensor-laminar-power.md) and [triangle rank at modulus two](../proofs/tensor-laminar-sparse.md) |
| [tdcsg_quantum](../../.codex/agents/tdcsg_quantum.toml) | [Hidden loss and survivor order](../proofs/hidden-spin.md), [Three paired matrices](../proofs/spin-quartic.md), [Two-site confidence](../proofs/physics-lens-projector.md), [Optimal amplitudes](../proofs/physics-mode-control.md), [Two-mode improvement](../proofs/physics-marker-tilt.md), [Exact perfect-cut optimum](../proofs/physics-qutrit-perfect.md), [Qutrit purity inequalities](../proofs/physics-qutrit-gap.md), [Qutrit test](../proofs/referee-report-joint-tail.md), [Two erasures](../proofs/physics-joint-tail.md), [Erased-reference spectral tails](../proofs/physics-memory-tail.md), [One extra survivor with finite spin phases](../proofs/physics-surplus-memory.md), [Approximate memory under flagged erasure](../proofs/physics-approximate-orbit.md), [Orbit budget for collective memory](../proofs/physics-weighted-orbit.md), [Collective memory under flagged erasures and unknown faults](../proofs/physics-collective-memory.md), [Finite coherent preparations at the purity edge](../proofs/physics-purity-list.md), [Quantum error correction](../walls.md), stationary and moving alphabets, erasures, [matching codes on adjacent squares](../proofs/walls-matching-code.md), [exact joint square capacity](../proofs/physics-square-census.md), [natural boundaries of the optimal dimensions](../proofs/physics-square-boundary.md), [phase-register capacity](../proofs/physics-phase-code.md), [optimal qubit recovery](../proofs/physics-qubit-recovery.md), [worst-input recovery from overlapping records](../proofs/physics-record-radius.md) and [finite ancilla budgets for readable flags](../proofs/physics-flag-budget.md) |
| [tdcsg_holography](../../.codex/agents/tdcsg_holography.toml) | [Optimal marker test and decoder](../proofs/physics-marker-optimum.md), [Recovery error at dimension ten](../proofs/physics-marker-rate.md), [Orbit counts and route markers](../proofs/physics-orbit-attainment.md), [One transposition](../proofs/physics-single-swap.md), [Capacity of the reflected packing](../proofs/physics-paired-loss.md), [Reflected rank test](../../TDCSG/Physics/PairedLoss.lean), [Reversed packing](../proofs/walls-marker-annuli.md#earlier-crop-with-original-and-reversed-packing), [Nine-row error](../proofs/physics-reflection-cost.md), [Capacity across reflected erasure cells](../proofs/physics-cross-cell.md), [Exact memory on the frozen transfer apparatus](../proofs/physics-loss-circulation.md), [Hidden loss disks and coherent alignment](../proofs/physics-hidden-location.md), [Coherent grouping after finite occupation erasure](../proofs/physics-zoom-decoder.md), [Equal coherent spectra and phase references](../proofs/physics-blind-spectrum.md), [Regional observables](../proofs/physics-holography.md), [primitive three-label readout](../proofs/physics-primitive-readout.md), reconstructible subspaces, [positive simultaneous detectors](../proofs/physics-simplex-detector.md), [adjoint tests](../proofs/physics-simplex-adjoint.md), [triangle phase](../proofs/physics-cyclic-selector.md), [controlled loop products](../proofs/physics-loop-selector.md), [overlapping erased records](../proofs/physics-record-holonomy.md), [joint readout of the square action](../proofs/physics-action-readout.md) and [signed sector bounds](../proofs/physics-square-census.md) |
| [tdcsg_spin](../../.codex/agents/tdcsg_spin.toml) | [Compatible spin lifts](../proofs/physics-spin-section.md), [Two squares and 1,024 lifts](../proofs/smoothing-square-extension.md), [Full spin fibres](../proofs/physics-hinge-frames.md), [Hinge permutations and masks](../proofs/physics-hinge-position.md), [Signs on two cycles sharing one site](../proofs/physics-hinge-spin.md), [Sign masks on a strict parked register](../proofs/physics-parked-spin.md), [Simultaneous matching and signed cyclic laps](../proofs/physics-spin-wrap.md), [Signed mixed-order spelling at one site](../proofs/walls-mixed-spelling.md), [Strict spin masks and permutation words](../proofs/physics-spin-mask.md), [Signed transport and minimum clock dimension](../proofs/physics-spin-clock.md), [Exterior odds and marked chords](../proofs/walls-spin-odds.md), [Spin transport](../proofs/physics-spin.md), [collective memory on the smooth triangle](../proofs/physics-triangle-memory.md), [literal-word selectors](../proofs/walls-spin-selector.md), [signed saturation edges](../proofs/physics-signed-edge.md), [multiset recovery and ordered marks](../proofs/physics-spin-multiset.md), entanglement, renormalization, [fivefold weak mixing](../proofs/walls-weak-mixing.md), [spatial propagation and compact operators](../proofs/walls-spin-propagation.md) and critical behavior |
| [tdcsg_spectra](../../.codex/agents/tdcsg_spectra.toml) | [Sharp quadratic power for equal triples](../proofs/mask-variance.md), [Dominant masks](../proofs/equal-walk.md), [Progression power and sublevel estimates](../review/inversion.md), [Arbitrary masks](../proofs/walls-mask-power.md), [When three shortest routes are necessary](../proofs/physics-lift-span.md), [All 3,840 spin costs](../proofs/physics-lift-cost.md), [Signs at optimal cost](../proofs/physics-shared-clock-spin.md), [Odd tick permutations](../../scripts/smoothing/RegisteredPeriod.lean), [Shared registrations](../proofs/physics-shared-clock.md), [Marked clock under uncertain registration](../proofs/physics-thick-clock.md), [Cyclic acquisitions and phase budgets](../proofs/holonomy-cyclic-sensor.md), [Anonymous stride blocks and local factors](../proofs/holonomy-anonymous-stride.md), [Stride matrix Mellin integral and determinants](../proofs/holonomy-stride-mellin.md), [Paired cotangent sums and the Dirichlet functional equation](../proofs/holonomy-cotangent-spectrum.md), [Multiplication and polygon geometry](../proofs/holonomy-multiplicative-spectrum.md), [Arithmetic spectra](../proofs/physics-spectral.md), [dyadic tangent returns](../proofs/physics-dyadic-return.md), [analytic clocks and positive cut mixtures](../proofs/physics-return-clock.md), [reciprocal grid identification and coprime multiplication](../proofs/holonomy-reciprocal-grid.md), [arithmetic classification at every size](../proofs/holonomy-clock-classification.md), [periodic phase blocks](../proofs/physics-phase-sector.md), [same-state zeros](../proofs/physics-phase-compression.md), clocks and Hilbert–Pólya tests |
| [tdcsg_smoothing](../../.codex/agents/tdcsg_smoothing.toml) | [Exact phase test and fixed seeds](../proofs/smoothing-tuple-torus.md), [Sharp loss budget](../proofs/smoothing-drift-two.md), [Recovering cuts after deletion](../proofs/smoothing-drift-survivors.md), [Real drift intervals and words](../proofs/smoothing-drift-bands.md), [Equal periods](../../TDCSG/Smoothing/RegisteredPeriod.lean), [Detuned loss](../proofs/smoothing-detuned-loss.md), [Moving phase thresholds](../proofs/smoothing-drift-window.md), [One lost reading at zero drift](../proofs/transport-synthesis.md#what-one-lost-tick-costs), [Slow resonance, order ambiguity and moving windows](../proofs/smoothing-slow-resonance.md), [Crossings before entry and detuned decoding](../proofs/referee-report-collar-transport.md), [First outer entry and pulse replay](../proofs/smoothing-outer-entry.md), Smoothly varying rotations, [vanishing caps and split support](../proofs/smoothing-signed-cap.md), [passage clocks at moving rates](../proofs/smoothing-twist-crossover.md), [fast-center recovery](../proofs/smoothing-edge-recovery.md), [random twists and occupation laws](../proofs/smoothing-random-twist.md), [finite Fourier orbits](../proofs/smoothing-fourier-orbit.md), [simultaneous density](../proofs/smoothing-tuples.md), [common invariant measures](../proofs/smoothing-invariant.md), [rim coding and periodic lifts](../proofs/smoothing-rim.md), [marked returns at tangency](../proofs/smoothing-tangent.md), [first escape from a finite hard orbit](../proofs/smoothing-escape.md) and comparison with [sharp disk tests](../supercritical-radii.md) |
| [tdcsg_algebraicity](../../.codex/agents/tdcsg_algebraicity.toml) | [Algebraic bounds with one disk free](../proofs/finite-window.md), [Word clearance](../proofs/critical-word-margin.md), [The rank-four obstruction](../proofs/critical-cubic-rank.md), [The quartic infimum](../proofs/critical-quartic-tracks.md), [Minimal spellings and residue counts](../proofs/critical-spelling-reduction.md), [Sharp placement contacts](../proofs/critical-sturmian-two-rims.md), [Strict rephasing](../proofs/critical-sturmian-strict.md), [Optimal placement](../proofs/critical-sturmian-placement.md), [Sturmian obstructions](../proofs/critical-sturmian.md), [Fixed-word realization and cost](../proofs/transport-synthesis.md#which-slopes-occur), [Critical active triples and itinerary recovery](../proofs/critical-active-triples.md), [Reduced switches and separately centered triples](../proofs/critical-reduced-pair.md), Algebraicity of thresholds, [sevenfold palindromes and mixed frame tests](../proofs/critical-restricted-cycle.md), [prime-power substitutions and escaping tubes](../proofs/critical-switch-substitution.md), [planar rank, mixed gaps and varying tubes](../proofs/critical-planar-rank.md), [finite frame heights](../proofs/critical-depth-height.md), [projection gaps](../proofs/critical-projection-height.md), [mixed frame gaps](../proofs/critical-mixed-frame-gap.md), [frame count bounds and radius algorithms](../proofs/critical-frame-rate.md), [three-block test and fixed lens](../proofs/critical-fixed-lens.md), [critical orbit measure](../proofs/critical-orbit-dimension.md), [crossing components at the overlap maximum](../proofs/critical-strip-marker.md), finite isolation, [order-seven bounds](../proofs/seven-frontier.md) and parameter dependence |
| [tdcsg_continuation](../../.codex/agents/tdcsg_continuation.toml) | [Tail rigidity](../proofs/holonomy-mahler-tail.md), [Height and cancellation](../proofs/holonomy-mahler-height.md), [Algebraic values and the threshold](../proofs/holonomy-mahler-value.md), [Least level and degree near a tie](../proofs/continuation-price-floor.md), [The first principal tie](../proofs/holonomy-principal-floor.md), [Degree ratios and bounds](../proofs/holonomy-degree-balance.md), [Exceptional readings](../proofs/holonomy-exceptional-reading.md), [All character orders](../proofs/holonomy-full-trace.md), [Odd character orders](../proofs/holonomy-odd-trace.md), [Degree-sensitive norm gap](../proofs/holonomy-reading-norm.md), [Real reading precision](../proofs/holonomy-reading-precision.md), [Twelfth-root carry](../proofs/holonomy-twelfth-carry.md), [Real character readings and the odd gate](../proofs/holonomy-real-thermal.md), [Positive real samples of periodic Dirichlet entries](../proofs/holonomy-real-jet.md), [One rational reading of a character row](../proofs/holonomy-rational-row.md), [Signed samples and path domains](../proofs/holonomy-spin-germ.md), Direction 10, analytic continuation along arbitrary complex paths, [scalar residues and jets](../proofs/holonomy-residue.md), [word atlases](../proofs/holonomy-word-atlas.md), [periodic Dirichlet series](../proofs/holonomy-periodic-series.md), [logistic power-cover residues](../proofs/holonomy-thermal-cover.md), [finite return resolvents](../proofs/holonomy-return-resolvent.md), [single-cut identification](../proofs/holonomy-finite-clock.md), [dyadic natural boundaries](../proofs/holonomy-natural-boundary.md), [sharp finite exit designs](../proofs/holonomy-width-design.md), intrinsic chart rings, finite tests and [branch fidelity](../proofs/holonomy-branch-detector.md) and [finite differential-obstruction tests](../proofs/holonomy-jet-obstruction.md) |
| [tdcsg_tiling_qecc](../../.codex/agents/tdcsg_tiling_qecc.toml) | [Patch erasure](../../TDCSG/Physics/CodePatch.lean), [Fivefold window](../../TDCSG/Walls/OrbitMeterWindow.lean), [Registered samples](../../TDCSG/Walls/StarModel.lean), [Li and Boyle](https://arxiv.org/abs/2311.13040), [Batle and Bednorz](https://arxiv.org/abs/2607.15326) and [bounds to test](physics-directions.md#11-which-erasures-can-a-tiling-code-survive) |

</details>

## Portable goal

The model policy below is specific to this project’s research campaign,
and all role files leave the choice of model open.

```text
/goal Discover what geometry, arithmetic and information two rotating disks generate, preserve and recover. Follow AGENTS.md. Work in the worktree of codex/holonomy.

Work Lean-first. Read definitions, typecheck compact nonvacuous statements and test counterexamples in Lean before proofs. Check public imports, downstream examples and axioms before prose. Follow Mathlib style. No sorry, native_decide or new axioms. Check primary literature and prove required external results in Lean. Independent reviewers inspect definitions, types, hypotheses and proofs, rebuild and run fresh downstream tests before reading reports.

While active, repeat automatically unless I name a stopping cycle. Finish its synthesis, review and check-in, then stop before next-cycle preparation, rollover or launches. Respect pauses.

Step 0, once. Have tdcsg_generalist agents build and independently verify the Mathlib tile foundation in notes/planning/physics-directions.md before specialist turns.

One specialist turn per active track per cycle. Keep IDs.

1. Test Hearn's Penrose observation in one interior orbit above onset. Test selection rules against controls, substitutions, projections and exterior walls.
2. Reconstruct geometry from arcs, transported tests, orbit cuts, covering radii and calibrated correlations. Resolve what frequencies miss.
3. Recover geometry from arithmetic tensors. Test simultaneous cut ranks, crossing obstructions, stability and observable algebras.
4. Study quantum and hybrid channels, decoders and capacity under motion, erasure and noise. Test complementary recovery and spin or fermionic information.
7. Study harmonic analysis and sparse recovery. Seek sharp powers for arbitrary translation masks, small-value bounds and intrinsic spectral predictions.
8. Quantify simultaneous control by smooth rotations. Compare sigmoid and Fourier limits, mixing, entropy, escape and boundary layers.
9. Seek algebraicity proofs, bounds and obstructions for equal and mixed critical radii, including seven.
10. Develop analytic and algebraic continuation within and beyond TDCSGs. Study germs, residues, jets, branch certificates, holonomy, parameter loops and arithmetic sampling. Separate equivalence, computability and stability.
11. Compare tiling-derived quantum codes across crystallographic and non-crystallographic orders. Separate generated geometry from imposed labels. Test Wang, Hat, Spectre, Penrose and Ammann–Beenker families and bounded defects. Apply d ≤ VCdim(F) and its finite-alphabet extension. Compare connected and scattered losses at matched resources.

Use 5 (holography) on request under 3/4 and 6 (spin) under 4/8. Neither gets a scheduled turn. Skip fitted clocks, uncalibrated images and isolated radius refinements without a testable mechanism.

One coordinator delegates research, proofs, computation and independent review. Explicitly choose GPT-6.3 Astra or GPT-6.2 Sol per assignment, at most two of each concurrently. Queue excess work. Use .codex/agents/ and notes/planning/research-agents.md, including tdcsg_tiling_qecc for 11. Refresh briefs. Pass them directly if needed.

Read notes/planning/{research-map,research-brief,agent-ledger}.md and keep them local and untracked. Log launches once by primary role. Track completion separately. Choose unserved active tracks by fewest lifetime research launches, then ID. Consultations, reviews and generalists take no turns.

Maintain paper, Lean, paired figures, reproducible experiments and reports naming declarations and gaps. Separate Lean proofs, written work, experiments and conjectures. Record failures and next tests. Verify integrated builds, tests and kernel replay. Periodically push reviewed checkpoints including roles to that branch only.

Revisit all tracks after major discoveries. After nine turns have tdcsg_generalist synthesize arithmetic dimension, resource costs and symbolic reconstruction. Finish independent review and check in.
```
