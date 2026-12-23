# Dense forward orbits of radial twists

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../LICENSE)

Every forward orbit of two radial twists is dense in the plane when the turn
fractions are continuous on $\mathbb R$ and injective on positive radii, with
magnitude strictly between zero and a half turn there. The result allows either sign,
independent profiles with nonzero limits at infinity, and seeds at either
center. The more general `Forward.dense` says that every nonempty set mapped
into itself by both twists is dense. [Lean density statements](../TDCSG/Smoothing/Minimality.lean)

## The two generators

Put the centers at $0$ and $1$. A turn about $c$ sends $z$ to
$c+\exp(2\pi i f_c(|z-c|))(z-c)$, with $f_c$ measured in revolutions.
Forward words apply the two given generators, including the empty word.
The values of the profiles at zero play no role in the action, and the Lean
statements assume continuity on all of $\mathbb R$. For centers $a\ne b$,
the similarity $w=(z-a)/(b-a)$ gives the normalized action with profiles
$r\mapsto f_c(|b-a|r)$. [Definitions and iterates](../TDCSG/Smoothing/Basic.lean)

For $n\ge2$, $h>0$ and $s\in\{-1,1\}$, the logistic formula is

$$
 f(r)=\frac{s}{n\,[1+\exp((\phi(r)-\phi(R))/h)]}.
$$

Taking $\phi(r)=r$ or $\phi(r)=r^2$ gives the two logistic corollaries.
The two generators may choose their coordinates, signs, orders, radii $R$,
and widths $h$ independently. Affine rescaling of the radial coordinate
for a change of units is covered by the same theorem.
[Lean logistic profiles](../TDCSG/Smoothing/Profiles.lean)

## Finite counts force accumulation

Suppose a nonempty forward-invariant set meets every ball in finitely many
points. The truncation at either center is permuted by its own twist. The
first two angular harmonics vanish under summation with any radial weight.
Here the strict bound excludes periods one and two at positive radius.
The second and fourth moments of the distance to the opposite center give
a quadratic upper bound on the number of point-center pairs in a ball and
a linear upper bound in shells of fixed width. A separate corollary from
these bounds excludes locally finite sets whenever one turn magnitude is
$o(1/r)$, with no regularity assumption on the profiles.
[Moment and shell estimates](proofs/smoothing-moments.md)

For continuous injective profiles, strict monotonicity and bounded variation
on the positive ray give a common window of width ten at radius $j$ with
variation smaller than $1/K^2$ on each side. The ratio $K^2/j$ can be made
arbitrarily large. Each turn can change the norm from zero by at most two,
so a nonempty locally finite forward-invariant set must visit the window.
At most one realized radius per center can have period at most $K$, because
distinct rationals with those denominators differ by at least $1/K^2$.
Each opposite radius meets a polygon in at most two points. Switching
centers twice then gives at least $K^2/4$ point-center pairs in the shell,
contradicting the linear upper bound. [Window argument](proofs/smoothing-windows.md)

## From accumulation to density

Continuity makes the orbit closure forward-invariant. A bounded infinite
subset supplies an accumulation point. If it is a center, the other twist
moves it off both centers. Two fixed radii about different centers meet in
at most two points, so nearby points vary in radius about at least one center.
An irrational limiting turn supplies a full circle by recurrence. At a
rational limiting turn, the small nonzero differences from that turn can be
multiplied to approximate every angle on the limiting circle. Integer
multiples in this argument are limits of forward powers.

The centers of all contained circles of a fixed positive radius form a
closed set. On a circle about a different center, the rational turns have
countably many preimages. At the other points the entire orbit circle is
available. Closedness then gives invariance of the set of centers under all
rotations about $0$ and $1$. For a nonreal target, any closest point of this
set must minimize distance on its rotation circle about each center. This
puts it on both lines from the target to the centers, hence at the target
itself. Closedness fills the real axis as well.
[Accumulation and propagation](proofs/smoothing-density.md)

## Common invariant measures

Under the same hypotheses, a locally finite Borel measure preserved by
both twists is a finite nonnegative scalar multiple of planar area.
Every positive multiple has infinite total mass, so the only finite
common invariant measure is zero. The theorem applies to mixed logistic
and cubic logistic turns with independent parameters.

Invariance first excludes atoms. On a circle about either center, all
but countably many points have an irrational turn about the other
center and can visit the circle only finitely often. Recurrence in a
bounded invariant ball makes that circle null. Measurably selecting
forward powers and taking limits on compactly supported tests gives
all rotations about both centers. Their compositions give every
translation, and additive Haar uniqueness gives the classification.
Each Borel measurable radial twist preserves area, including profiles
with jumps. Common area ergodicity is a written consequence.
[Invariant-measure proof](proofs/smoothing-invariant.md) ·
[Lean classification](../TDCSG/Smoothing/Invariant.lean) ·
[Independent review](proofs/referee-report-smoothing-invariant.md)

## Random forward words

Choose the generators independently at each step with fixed positive
probabilities. For squared-radius logistic twists with orders at least
two, write $\alpha\le\beta$ for the two inverse widths. Allow either
sign at each center when the rates differ and require matching signs
when they agree. From any fixed seed the path almost surely visits
every nonempty open set infinitely often. Its first passage to a high
potential level, divided by the corresponding clock, tends in law to
a mean-one exponential. The centered and scaled maximum level has a
Gumbel limit.

Let $R_n=\sqrt{\log n/(2\beta)}$. With unequal rates, the positions
through step $n$ fill a disk of radius $R_n+1$ about the slower center.
With equal rates they fill the $R_n$-neighborhood of the center segment.
The Hausdorff error tends to zero almost surely in the original units
with center separation one. After dividing positions by $R_n$, the
empirical distribution converges in probability to uniform disk area.
On almost every path its subsequential limits include every mixture
of uniform area and uniform rim measure, and only those mixtures.

These limit laws have written proofs under more general exponential
tail hypotheses. Lean proves the discounted stopping identity and a
conditional limit for finite words with growing deadlines.
[Exterior estimates](proofs/smoothing-random-twist.md) ·
[First passage and occupation](proofs/smoothing-random-extremes.md) ·
[Lean statements](../TDCSG/Smoothing/RandomExtremes.lean) ·
[Independent review](proofs/referee-report-random-extremes.md)

### When the two rates approach each other

Keep the system fixed during each run but allow its parameters to
vary between runs. For matching exterior signs, the fraction of
the total weighted potential contributed by the faster center gives
a single integral for the radial variance on every high level.
For compact families of positive squared-radius logistic or cubic
logistic turns, keep both weights away from zero and the starting
points in a fixed compact set. At level $b$ the mean passage time
divided by the integral clock differs from one by $O(1/b)$. The
Laplace transform on that clock differs from the mean-one exponential
transform by the same order at each fixed positive argument.

Let the clock at $b_n$ equal $n$, with rates $\alpha\le\beta$ in
squared distance. Set $\tau_n=\min(1,(1-\alpha/\beta)\sqrt{b_n}/2)$.
In probability the cloud approaches the union of disks of radii
$R_n+\tau_n$ at the slower center and $R_n$ at the faster center
in Hausdorff distance. At a bounded signed gap between the squared
radii at inner tangency, a narrow peak in directional support can
still reveal the faster center from a known slow origin. Opposite
signs can invalidate the potential coordinate as the rates approach
each other. Lean checks the change of variables under the contour
derivative hypotheses, geometric error bounds and a Gaussian limit
for the integral kernel. The moving-family laws are written proofs.
[Proof and numerical comparisons](proofs/smoothing-twist-crossover.md) ·
[Independent review](proofs/referee-report-crossover-rank.md)

### Recovering the faster center from exact prefixes

With distinct inverse widths, the sequence of unordered prefix pictures
with known horizons almost surely determines both centers, both rates,
the relative sign and the weighted amplitude ratio. Near the largest
level in each prefix, a full sampled turn is available before the
deadline. Its squared-radius envelope has a narrow signed disturbance
from the faster center. First angular moments remove the center
offset, and the largest absolute residual recovers the sign and ray.
The radial decoder tolerates point errors $o(A/r)$, where $A$ is
the leading squared-radius amplitude and $r$ the outer radius.
The matching ambiguity at scale $A/(2r)$ applies to outer contours.
The stochastic and geometric arguments are written proofs. Lean checks
the finite moment estimates, and the replay tests the decoder on
finite logistic words.
[Proof and replay](proofs/smoothing-edge-recovery.md) ·
[Independent review](proofs/referee-report-cover-memory-edge.md)

### Vanishing caps and opposite signs

When the rates approach each other and the faster potential contributes
a vanishing fraction $E$ on the forward ray at the outer level, the
support still has a Gaussian perturbation with angular width of order
$R^{-1/2}$ and amplitude $E/(2\gamma R)$. The slow origin can be found
from the first harmonic of evenly spaced support readings. The
completed-turn argument gives the limit in probability for matching
signs under the uniform passage hypotheses. For opposing signs the
trough conclusion assumes tightness of the largest physical squared
radius about $R^2$. A zero circle of the signed potential can make a
positive logarithmic level test register a passage at step zero.

For exact opposing exponentials, the forward support changes from one
axis point to two reflected points at a different gap from the radial
fold. The respective scaled thresholds tend to $2-\log 2$ and $1$.
Lean proves the full Cartesian support criterion with equality and the
finite frame error estimate. The radial-fold limit, quartic contact
under exact tuning and stochastic sampling use written proofs.
[Proof and replay](proofs/smoothing-signed-cap.md) ·
[Independent review](proofs/referee-report-cap-substitution.md)

### First outer entry

For opposing exponential tails a small positive reading can occur
beside the cancellation circle. If the forward value on a larger
circle strictly exceeds the target, the whole circle separates
these hits from the far exterior. Under the fast-to-slow ratio
bound, Lean brackets the first exterior hit by two squared-radius
tests along any sampled path. A balanced logistic pair has the same
target level after shifting the fast gap. Its zero curve uses the
original gap.

In the regular regime with limiting scaled gap $D>1$, a walk started
inside the outer graph arrives close enough to sample the full
support, or a clipped angular window, on its next turn. This written
proof uses independent letters and a positive lower bound on mean
angular drift in units of the target. That bound fails at the fold.
For one turning circle a separate clearance test guarantees that the
smooth flag preserves the prefix needed for [period recovery](walls.md#how-many-ticks-identify-the-order).
[Proof and walk replay](proofs/smoothing-outer-entry.md) ·
[Lean brackets](../TDCSG/Smoothing/OuterEntry.lean) ·
[Independent review](proofs/referee-report-spin-stride-entry.md)

### Crossings before entry and decoding with detuning

The inverse drift of a cutoff bounds both early hits and the discounted
number of marked transitions before a hit. The written regular-band
estimate gives a lower passage scale of $1/(R^3\eta^2)$ from a fixed
compact core, where $\eta=e^{-\alpha R^2}$. A first-order angular
correction gives this bound for point starts. A compact covering
argument gives many sampled crossings in both directions for bounded
area densities. A matching passage upper bound remains open.

For one turning circle, each tick whose arc bound reaches the hard
clearance adds one possible substitution. The order-eight example has
one such tick in its 31-bit record. With uncalibrated radii, orders six
and seven can produce the same entire smooth record at a common width.
[Proof and rational replay](proofs/smoothing-collar-transport.md) ·
[Independent review](proofs/referee-report-collar-transport.md)

### A slow resonance at orders three and six

A single turning circle and a common positive logistic width can
produce periods four and eight at orders three and six. With
independent starting phases and up to $t$ substitutions per
candidate, the sharp distinguishing length is $8t+7$ at this
resonance. An arbitrarily small negative detuning can remove the
last distinguishing hit at that length even when every sampled
point has strict clearance. On windows of $8N$ ticks the minimum
disagreement fraction is within $|d|+1/N$ of the integrated grid
curve at total drift $N|d|$, where $d$ is the drift per eight ticks.
[Proof and phase sweep](proofs/smoothing-slow-resonance.md) ·
[Independent review](proofs/referee-report-resonance-triples.md)

### When one reading is missing

Each clock still advances at every scheduled tick. Each explanation
can place the loss at a different tick and change up to three surviving
bits. With the same calibrated logistic profiles at orders three and
six, the sharp lengths depend on the speed.

| Drift per eight ticks | Intact | Scheduled with one loss | Received |
| --- | ---: | ---: | ---: |
| $-8/225$ | 30 | 37 | 36 |
| $0$ | 31 | 37 | 36 |
| $8/175$ | 29 | 34 | 33 |

The [finite phase test](proofs/smoothing-detuned-loss.md) covers all
real starting phases for every rational rate in the calibration range.
The closed flag makes a boundary phase essential when a rising edge
for one reading meets a falling edge for another. The test keeps both
the edge and a point in the adjacent open interval.
[Independent checks of the thresholds and the full grid](proofs/referee-report-lost-ticks.md)

### A sharp change at exact resonance

![Order-six phase intervals and the separating lengths for orders three and six](figures/physics/drift-bands.svg)

Keep one unknown deletion and up to three substitutions per candidate.
Over **all real drifts** $|\delta|\le1/10$, the [sharp duration theorem](proofs/smoothing-drift-bands.md)
gives ten intervals of constant nominal length, counting the isolated
point at zero. In particular, arbitrarily small drift can increase
the observation cost in either direction.

| Drift | First sufficient nominal length |
| --- | ---: |
| $-24/875<\delta<0$ | 40 |
| $\delta=0$ | 37 |
| $0<\delta<24/725$ | 39 |

The full words contain information that disappears in the minimum
length. At $\delta=24/925$, the longer clock first admits a hit at
both ticks 0 and 37 as drift increases from zero. The threshold stays
at 39. The [word comparison](../TDCSG/Smoothing/DriftBandsWords.lean)
applies to every window through length 40. At length 40 the two sets
of possible words together distinguish thirteen classes of drift,
while the duration takes eight distinct values.

All thirteen distinctions survive one unknown deletion. More
precisely, take all possible phases on each clock and all possible
choices of the lost tick. The two sets of 39-bit records determine
exactly the same drift class as the two sets of intact 40-bit
records. A single observed record can fit more than one class.
The [proof](proofs/smoothing-drift-survivors.md) uses gaps between
hits to constrain the missing position. For example, two hits two
places apart on the short clock force the loss between them.

Shorter windows can lose a distinction. At length five the intact
words at drifts $-1/10$ and zero differ, but the sets of four-bit
survivors agree for both clocks. Lean proves this is the
[first such length](../scripts/smoothing/DriftFirstMerge.lean).

For forty scheduled ticks the [sharp cutoff](proofs/smoothing-drift-two.md)
is **twenty deletions**. Keep the two clock labels, allow all phases
and compare sets of records with exactly the specified number of
ticks missing at arbitrary positions. For every drift in $[-1/10,1/10]$
and every loss count through nineteen, the pair of sets still
distinguishes all thirteen classes. Nine [subsequence tests](../TDCSG/Smoothing/DriftTwo.lean)
of length at most 21 suffice. Each asks whether the pattern can
occur in order, with gaps allowed. A pattern present in an intact
word extends to a surviving record of any length from its own
length through forty.

At twenty losses the drifts $-1/10$ and $-88/975$ become
indistinguishable. The longer clock already has the same intact
language at both drifts. On the shorter clock both admit
$(0110)^{10}$. Split this word into twenty adjacent pairs. Each
pair contains both bits, so selecting one per pair produces any
twenty-bit word. Deleting more ticks preserves the equality.

Two losses also merge classes at window lengths five, six and
seven. At length 42 even the comparison list for length forty
is insufficient. For $0\le\delta\le1/10$, ask whether the shorter
clock can have hits at surviving indices $0,1,3,4,6,39$ after
two deletions. The answer is yes exactly for $\delta\le88/1025$.
Thus $2/25$ and $9/100$ can be distinguished there. The
[window proofs](../TDCSG/Smoothing/DriftTwoWindows.lean) allow the
two losses at arbitrary positions.

### Equal periods can hide the rotation order

At drift $8/175$ both signals have least period 175 for **every**
starting phase. One moves by $44/175$ of a turn per tick and the
other by $22/175$. From a common starting angle, one visits the other’s
sites at twice the tick index. Doubling permutes the 175 ticks.
Counting all the hits in a full period therefore cannot distinguish
the orders. In sequence, 33 surviving readings distinguish them even
with three substitutions and one unlocated loss. At $-8/225$ the
corresponding counts are 225 and 36.

The [period theorem](../TDCSG/Smoothing/RegisteredPeriod.lean) covers
odd reduced denominators. [Two counterexamples](../scripts/smoothing/RegisteredPeriod.lean)
explain the hypotheses. At negative drift, independent phases can
give 82 hits against 81. At zero drift and the same angle, doubling
has only four distinct images among eight ticks.


Two related problems clarify which assumptions the test needs.
[Frid and Jamet, equation (1)](https://arxiv.org/pdf/1302.3722#page=1)
use a half-open arc for binary rotation words. Here both endpoints
count as hits. [Smagloy, Welter, Wachter-Zeh and Yaakobi](https://arxiv.org/abs/2005.09352)
study codes for a deletion and substitutions. Here the possible
messages come from disk orbits. Two records with different initial
phases can represent the same order, so only collisions between
orders prevent decoding.

## One forward word for two seeds

Given two distinct seeds and any distance threshold $B$, one common
forward word puts their images farther than $B$ apart. The proof first
uses one-point density to send the second image beyond norm $B+1$.
If all suffixes kept the pair within distance $B$, successive powers
of either twist would force equality of the two distances to its centre.
The distinct images would then be conjugates. One further turn about
zero breaks this relation because its phase has nonzero imaginary part.

On a compact set of possible seeds, for every resolution $\delta>0$ a
finite collection of words suffices to separate every pair at distance
at least $\delta$ by more than $B$. For endpoint error at most $E\ge0$,
use $B=2E$. Run each word from the original seed. Any two seeds consistent
with every measured endpoint are then less than $\delta$ apart. Word
lengths and tolerance for errors during the twists remain open.

Both conclusions apply to the signed logistic turns above and to the
signed cubic logistic turns. The cubic formula multiplies $s/n$ by
$3x^2-2x^3$, where $x$ is the logistic activation. The strict increase
on $[0,1]$ also gives dense forward orbits for both cubic turns.
[Separation and readout proof](proofs/smoothing-separation.md) ·
[Lean profiles](../TDCSG/Smoothing/SeparationProfiles.lean) ·
[Independent review](proofs/referee-report-taylor-separation.md)

## One forward word for a finite tuple

Apply each letter to every coordinate. For continuous profiles injective
on positive radii, the tuples with dense orbit form a dense countable
intersection of open sets in every finite product of planes. A particular
tuple qualifies if its orbit closure contains a product of circles of
positive radii. Lean proves both statements without the half-turn bound.
For example, $f_0(r)=f_1(r)=r$ gives generic density even though the
distinct pair $(0,1)$ is fixed.

Here is a test for a **given** tuple. Pick either center and
suppose no seed lies there. Measure the first turns $a_i$ in
revolutions. The [closed orbit of a repeated letter](proofs/smoothing-tuple-torus.md)
allows exactly the phase vectors $b$ for which
$$
k\cdot a\in\mathbb Z\ \Longrightarrow\ k\cdot b\in\mathbb Z
\qquad(k\in\mathbb Z^n).
$$
If $1,a_1,\ldots,a_n$ are rationally independent this gives a full
product of circles. With both letters available a single forward
word can then take the tuple into any prescribed product of open
balls. The same conclusion holds if a tuple passing this test is
in the orbit closure.

For instance, use $f(r)=1/(2(1+\exp(r^2)))$ at both centers and take
the two positive real seeds $\sqrt{\log(4/u-1)}$ with $u=\sqrt2,\sqrt3$.
Their turns about zero are $u/8$, which pass the test. In contrast,
repetitions with turns $(\sqrt2,2\sqrt2)$ miss the phase target
$(0,1/2)$ because of the relation $(-2,1)$. Lean checks both
[examples](../scripts/smoothing/TupleTorus.lean). Even with relations, a
coordinate whose turn lies outside the rational span of one and the
turns at selected sites can trace its circle in the closure while
those sites remain fixed. [Angular motion](../TDCSG/Smoothing/TupleTorusMotion.lean)

Even if **both** initial vectors have a relation, the common
forward orbit can be dense. At centers $0,1$ take profiles $r$
and $\sqrt2 r$, with the two starting points $-1,\sqrt2$. The
first left turn is integral. The right turns satisfy $a_1+2a_2=4$.
In the closure of the repeated left turns we can hold the first
point fixed and turn the second by a quarter revolution. Now the
right turns are $2\sqrt2,\sqrt6$, rationally independent together
with one. This is enough for density.
[Lean test](../scripts/reviews/CrossingsReview.lean)

**Distinct points on a single circle.** Suppose $f$ is continuous,
injective at positive radii, and $f(r)$ is irrational for some $r>0$.
Use the squared-radius logistic twist about one, with positive order
$n$, nonzero width and nonzero multiplier. From **any** finite list
of distinct points on $|z|=r$, common forward words approximate
every list of destinations. The target points may even coincide.

Under these hypotheses, distinctness is necessary as well as
sufficient. Equal inputs stay equal. Two different inputs can
get arbitrarily close to any one common target, but injectivity
prevents an exact collision. The irrationality hypothesis also
has content. For $f(r)=r$ the right centre $1$ stays fixed under
both generators. [Lean checks](../scripts/reviews/BoundaryPolesReview.lean)

Here the initial left turns all agree. After a common left rotation
the right turns are proportional to reciprocals of
$1+\exp(A-B\cos(t+\theta_j))$. Continuing in the complex angle $t$
usually isolates a zero of one denominator where all others are
nonzero. This rules out a persistent linear relation involving that
point. At $A=0$, however, opposite points give reciprocal terms
whose sum is one. No common angle breaks that identity.

The identity still permits turning the two points in opposite
directions about one. Align them vertically first. Their next
positions are conjugates, with a common varying distance to zero.
This permits turning the pair together about zero at a new radius.
There one can move either point independently. Taking limits gives
that freedom at the original radius too.
[Proof by analytic continuation](proofs/smoothing-sigmoid-poles.md) ·
[Two and four resonant seeds](../scripts/smoothing/SigmoidPoles.lean)

The [unequal-speed theorem](proofs/smoothing-sigmoid-sweep.md) lets
the points start on different circles. Assume a continuous left profile
injective at positive radii and a squared-radius logistic right profile.
Suppose every point of the plane has a forward word reaching a position
with an irrational turn about a centre distinct from that position.
Then one forward word approximates any
prescribed targets for all distinct inputs simultaneously. Comparing
decay along two vertical lines in the complex angle shows that the
only persistent terms from moving points are centered opposite pairs
with equal coefficients. The [three-point test](../scripts/smoothing/SigmoidSweep.lean)
keeps two coordinates fixed while freeing the third in the orbit closure.

### Arbitrary starts and widths

For a pair of signed logistic turns in **squared** radius, let each order
be at least two. The signs, radius parameters and nonzero widths may be
chosen independently. Given distinct starts $z_1,\dots,z_k$, arbitrary
destinations $w_1,\dots,w_k$ and $\varepsilon>0$, there is **one forward
word** $L$ satisfying
$$
\max_{1\le i\le k}|L(z_i)-w_i|<\varepsilon
$$
for $k\ge 1$. A continuous left turn injective on positive radii with
$0<|f(r)|<1/2$ there also works. The
[irrational access theorem](proofs/smoothing-sigmoid-access.md)
uses [six real exponentials](proofs/physics-exponential-gram.md)
to exclude rational readings at all eight positions of a suitable
polygonal path. The path starts in an open region reachable from every
seed. No uniform length bound follows.

**How much does switching centers save?** For one explicit pair the
[separation cost](proofs/switch-growth.md) is logarithmic in inverse
initial distance. Put $p=(1+i)/2$. Use order two, radius $1/\sqrt2$,
width $\pi$ and opposite signs, negative on the left. Four left turns
and four right turns each fix $p$. In the basis $p,p-1$, the derivative
of the combined word sends $(x,y)$ to $(2x+y,x+y)$. Its effect persists
on a cone of nearby displacements up to a fixed positive separation.
For $p,p+\varepsilon p$ with small positive $\varepsilon$, reaching
that separation with either center alone requires at least a constant
times $1/\varepsilon$ turns. The [cost of reaching prescribed destinations](proofs/smoothing-shared-cost.md)
asks for more than separation.

The [public theorem](../TDCSG/Smoothing/SigmoidAccess.lean) gives
density in the space of all maps from the plane to itself with the
topology of pointwise convergence. This includes approximation to
constant maps on arbitrary finite samples. Yet for **any sequence**
of the words, the set of points that converge to a fixed destination
has planar area zero. The [sequence test](../scripts/smoothing/SigmoidAccess.lean)
uses preservation of area. For an open neighborhood of the destination,
the set eventually mapped into it has at most its area. Shrink the
neighborhood to the destination.


Two further results have written proofs. Any two nonempty open sets of
tuples communicate at every sufficiently large exact word length. The
starting tuple can depend on the length. For real analytic profiles on
positive radii, every distinct tuple has dense orbit if each single seed
can reach an irrational turn away from its center. The small-turn
hypotheses of the one-point theorem ensure this access when one profile
is logistic or cubic logistic in squared radius. A shared word preserves
coincident coordinates, so for repeated points the orbit closure then
consists of exactly the tuples obeying the original equalities.
[Tuple proofs](proofs/smoothing-tuples.md) ·
[Lean statements](../TDCSG/Smoothing/Tuples.lean) ·
[Independent review](proofs/referee-report-tuples-mixed-gap.md)

## Positive entropy from one fixed word

With centres $0,1$ and common radius one, choose a common order $n>0$,
a common sign and a squared-radius logistic width $0<h\le 1/100$.
Apply $2n$ of the turns about zero followed by $2n$ about one. The
closed sharp word fixes the whole plane, including both rims. The
smoothed word has a compact forward-invariant set with a continuous
factor onto the one-sided full shift on four symbols, giving entropy
at least $\log 4$ per full word of $4n$ letters.

On that set both squared radii differ from one by at most $h\log 7$.
The word tends to the identity at each fixed seed as $h\to0^+$.
For every such width there is a varying seed on $[1,21/20]$ whose
displacement is at least two. The factor gives all forward
itineraries. Each twist is injective, while the one-sided shift
identifies sequences differing only in their first symbol. The
factor must identify distinct seeds.
[Crossings and narrow-width limit](proofs/smoothing-horseshoe.md) ·
[Independent review](proofs/referee-report-entropy-phase.md)

## Two-sided coding and periodic seeds

With positive rotation and the same width bound, the half step $T$ is
the full turn block about zero followed by $z\mapsto 1-z$. The actual
word is $T^2$. Write $x_j=(|z_j|^2-1)/h$ for $z_{j+1}=T(z_j)$. The
compact set of starting points with $|x_j|\le3$ at every integer half
step is conjugate to the shift on paths with two sign vertices, two
loops at each vertex and one edge in each direction between them.
Each legal path determines one trajectory by contraction in the
scaled squared radii.

In the forward strip survivor, each periodic four-symbol itinerary has
exactly one periodic lift above the real axis and one below. For every
$m>0$, the $m$th word iterate fixes exactly $2\cdot4^m$ seeds in this
survivor, including seeds with shorter periods dividing $m$. On the
two-sided layer, [the fixed count and entropy](proofs/rim-trace.md)
are $9^m+1$ and $\log 9$ per full word of $4n$ letters. At $m=3$
the two counts are 128 and 730. There are three choices of mark
per half step. Two preserve the sign of the imaginary coordinate,
and one reverses it. A periodic mark record closes on its starting
side precisely when it includes an even number of reversals per
period. These statements concern a compact subsystem at positive
width. The entropy of the entire plane is a separate question.
[Two-sided coding and strip count](proofs/smoothing-rim.md) ·
[Independent review](proofs/referee-report-rim-depth.md)

Three observations need not distinguish all 730 periodic points.
At width $h=1/10000$, order seven and observation radius $1/2$,
[at most eight trajectories](proofs/rim-resolution.md) can be
pairwise distinguished. At radius $1/80000$ the maximum is 1458.
This count allows all starting points on the two-sided layer.
In general the growth rates at fixed small and sufficiently fine
width-scaled resolutions are $\log2$ and $\log9$ per word.

## Periodic records at tangency

With centres $0,1$ and common radius $1/2$, use the logistic
activation $x_h(r)=1/(1+\exp((r^2-1/4)/h))$. A powered block at
zero turns through $Nx_h(r)$ revolutions. Follow it by $z\mapsto1-z$
to define $T$. The actual word applies the blocks about zero and
one in order and equals $T^2$.

For $N\ge3$ and $0<h\le1/(4096N^3)$ there is a compact invariant
set conjugate to a two-sided shift. The consecutive winding labels
lie in $1,\ldots,N-2$ and sum to at most $N-1$. Each site also has
an independent upper or lower side label. Two circles give the site
from its side and its adjacent activations. Iterating the angle
equations contracts in the activation variables, giving a unique
orbit for each code. Lean proves this lift, equality of the code and
trajectory periods, and the physical return for each selected closed
record of positive even length. At saturation the observer keeps only
the upper source side, which is physically lower at odd half-steps.
Compact conjugacy and isolation of the periodic points have written proofs.
[Physical lifts in Lean](proofs/smoothing-tangent.md) ·
[Independent review](proofs/referee-report-tangent-lens.md)

For a fixed number $p$ of auxiliary steps, normalize the number of
distinct periodic records by $(2N)^p$. In the joint limit
$N\to\infty$, $h\to0^+$ the count tends to the volume cut out by
$x_i+x_{i+1}<1$ on the cyclic unit cube. The record limit has a
self-contained written proof. Counting all isolated points uses
an additional uniform finiteness theorem. The finite integer
checks and numerical replays run in standalone Lean.
[Proof and experiment](proofs/physics-tangent-spectrum.md) ·
[Plate 12](figures/physics/README.md#12-the-winding-triangle-at-tangency) ·
[Independent review](proofs/referee-report-tangent-spectrum.md)

## The hard-disk limit

For the squared-radius logistic profile, the activation at the disk rim
is $1/2$ at every width. Away from the rim the activation tends to the hard
test as $h\downarrow0$. Fix a sufficiently small neighborhood consisting
of balls of one radius about a finite hard forward orbit. Let $L_h$ be
the length of the shortest forward word exiting it. If the least
noncentral weighted squared-radius gap is $D>0$, Lean proves eventual
existence of an exiting word and $h\log L_h\to D$. The weight is one
for a logistic letter and two for a cubic letter with activation
$3s^2-2s^3$ in the logistic coordinate $s$. The signs, orders, radii
and profiles can differ between the two letters. The lower bound
tracks every short word, while the upper bound repeats one letter
after a fixed prefix to a minimizing hard site.

The written results for a tie between two exterior rates show how
swapping the signs or permitting inverse letters changes the factor
multiplying the exponential. The proof guide also compares the tails
of two ways of truncating the activation in Fourier modes.
[Escape law and examples](proofs/smoothing-escape.md) ·
[Independent review](proofs/referee-report-record-escape.md)

## Finite orbits from two Fourier harmonics

Replace the squared-radius logistic activation $s$ by
$P(2s-1)$, where $P(x)=1/2+3x/2-x^3$. This endpoint normalization
allows a sign reversal and a fixed circle. The injective density
theorem above does not apply.

For common $R,h>0$, order $n\ge3$ and either sign at each center,
the nonsingleton finite orbits have three, four, five or six sites.
Triangles give the first three sizes at order three. Two squares
sharing an edge give six sites at orders three and four. Lean proves
the singleton criterion and realizes every listed example from
every starting site. The written exhaustion allows two logistic coordinates
for the hexagon level at order seven. A separate
written argument gives density of every infinite orbit for two
fixed nonconstant polynomials with real algebraic coefficients
applied to squared-radius logistic activations, without clipping.

On the two squares the actual signed turns are zero or a quarter
turn. Lean transfers every common forward word to a table of site
permutations and half-angle phases. Both tuned orders give the same
table for all four orientation choices. With matched signs, they
agree at every word prefix. A signed ten-letter word returns all six
sites with phases $i,-i$ at two sites. The three-site triangle also
has an infinite-order phase at the center fixed by the right twist.
[Classification and witnesses](proofs/smoothing-fourier-orbit.md) ·
[Lift and word lengths](proofs/smoothing-square-lift.md) ·
[Independent lift review](proofs/referee-report-square-lift.md)

The [sharp two-square system](proofs/physics-hinge-frames.md)
has exactly the same set of spin actions on its six marked sites,
under the coordinate map $z\mapsto 2\overline z-1$. A smooth phase
$s$ acts by $\operatorname{diag}(\overline s,s)$ in the corresponding
affine frames. [The Lean comparison](../scripts/reviews/FramesCostReview.lean)
allows different words to represent the same action. It imposes no
agreement away from these sites.

On the register we can count exactly what the positions hide.
[Each of the 120 site permutations](proofs/smoothing-square-extension.md)
has 1,024 lifts. For each tuned profile and each fixed choice of
orientations these give [122,880 distinct actions](proofs/referee-report-spin-words.md)
on complex spin amplitudes and sites, since distinct ticks modulo eight
give distinct phases. Knowing the positions fixes the parity of each
phase in eighths of a turn, and the sign of the permutation fixes
their total modulo eight. These conditions suffice. For example
the five letters $BABAA$ in time order exchange three pairs of
sites. Every choice of phases above those exchanges survives
the second repetition as a nonidentity action. Of the 1,024 choices,
256 return on the fourth repetition and the rest on the eighth.
This rules out a choice of one lift per permutation that respects
composition. If we keep only the square of each phase, a
[consistent choice](../scripts/smoothing/SquareExtension.lean) becomes possible.
Colour the squares like a checkerboard. The difference in colour
between finish and start fixes a compatible squared phase
at each site.
