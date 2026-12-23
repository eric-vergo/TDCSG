# Independent review of reduced switches, mixed triples and approximate memory

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [reduced routes and triple criterion](critical-reduced-pair.md)
and the [conditional memory rate](physics-approximate-orbit.md)
pass review. The two infinite walks give upper witnesses. The
exact sevenfold first radius and its algebraicity remain open.
For memory the converse assumes joint finite matching in fixed
phase gauges. The comparison of gains from positive error requires
the loss fraction bounded strictly below half. The rate theorem
itself includes every loss fraction.

## Checking the digits and the two cuts

I decoded the two [certificates](../../TDCSG/CriticalRadius/SevenClosePair.lean)
by concatenating 32-byte little-endian limbs within each block,
then reversing the octal expansion padded to its prescribed length.
I obtained 115 and 117 blocks of 58,470 and 59,472 switches in
total. After reversing the second word and rotating the combined
word, the bridge begins $1232106543106$ and ends $012$.
Consecutive rotated copies join with different digits. On a lap I
accumulated the alternating sums in the six integral coordinates
of $1,\zeta,\ldots,\zeta^5$, replacing $\zeta^6$ by minus their
sum. I checked parity separately. All 825,594 pre-return signed
vertices were distinct, and the terminal row and parity were zero.
Replacing the initial digit by two made the test fail.

For each word below I stacked the **original** odd palindromes,
popping the top symbol on a match. The resulting words agreed
digit for digit with the line rule including both end gaps.
The interior lengths apply to both choices of route.

| Words in order | Full lengths after stack reduction | Interior lengths |
| --- | --- | --- |
| $121,323,123,321$ | 3066489, 4481795, 3774141, 3774141 | 707651, 707651, 707650, 707650 |
| $5432,1234,5434,1232$ | 5189444, 4481792, 5897098, 3774140 | 1061475, 1061475, 1061476, 1061476 |

The first two words and last two words use the same multiset of
pairs, overlapping in row one and disjoint in row two. The starting
offsets in row two are all even. Pair-dependent end costs cancel.
The interior length differences are $+2$ and $-2$. This excludes
additive images at these particular one-round cuts, leaving open
other cuts and higher powers.

For both routes I tested all $7\cdot6^2$ triples of digits with
unequal neighbours. An incoming gap of sign $d$ ends in $a_j-d$,
and the next gap starts in $a_j+e,a_j+2e$ for its sign $e$.
The first and last adjacent digits would agree just when $d\ne e$,
which is exactly when the central switch survives. Thus no further
cancellation propagates across a gap. The next sign supplies both
digits needed by [`encode_flatMap`](../../TDCSG/CriticalRadius/ReducedPair.lean).
The shorter representative depends only on the difference of
successive marks. Translating an entire input modulo seven rotates
all its interior gaps and turns by the opposite amount. Up to this
translation there were 48 eight-digit factors of the bridge.
I checked their short-route interiors, 112,280,536 switches in total,
without finding a repeated signed vertex within any one run.
Collisions between distant blocks remain possible.

## Legal limits and the mixed application

The untrimmed forward arc has even length. Its offset alternates
between $-D\bar z$ and $D\bar z$, so the budget holds up to the
last vertex. Removing the final switch gives the positive side
at the new test. Reversal exchanges the two sides because the
folded switch is involutive. At the sentinel the start is
$A_0(1/2)=1/2$ and the final negative side cancels the fictitious
last switch. This checks both end conditions of the splice.
The one-switch seed fits since $5/4-\cos(2\pi/7)<R^2$.

From the first iterate onward the initial digits $1,2$ agree,
so the distinguished initial symbol uses the positive next sign.
For a common prefix of length $b\ge2$, even discarding the last
undetermined turn leaves at least $(b-1)(117942-1)$ common
output digits. Hence every fixed prefix eventually stabilizes
and inherits a legal finite walk. This also justifies passing the
block encoding to the limit.

After digits 5 and 11 the marks agree with one another. The
intervening word has six distinct directions, with three signs
of each kind. The only rational relation on the seven roots is
proportional to the all-ones row, so the two visits differ.
My corresponding child indices were 2594721 and 6840629 on the
line and 1769127 and 3656195 on the shorter route. All four
child gaps began $5434$. At any later stage equal marks again
give the same first three gap digits and hence identical child
marks. The [distance formula](../../TDCSG/CriticalRadius/ReducedPair.lean)
therefore supplies a geometric sequence of distinct distances.
This proves infinite range without requiring injectivity.

For the physical tests the alternating sign matters twice.
The increment is $2(-1)^b\zeta^{i_{b+1}}$, so the slope
$\zeta^{-i_{b+1}}$ takes it to the vector between the two centers
in the required order. When seven divides both orders this
slope can be obtained from the incoming seventh root by forward
rotations at the current test. A frame can supply only two
pulled-back centers. Infinitely many different tests force
infinitely many frames, and a fixed seed has at most one frame
per slope at any given image.

The odd gap and the turn indicator give
$(-1)^{b'}=-(-1)^b d_b$ at the first child switch, starting at
the positive sentinel. Its conjugate-linear coefficient on
folded visits is $d_bD$. In the physical coordinates $u_b$
these signs cancel to give $-D$ on the conjugate input for
every piece, including the initial offset at zero. Parity and
the decorated edge determine all successive prefix offsets.
Two rounds give one strictly positive factor $|D|^2<1$.
Consequently three coordinates can choose different incoming
pieces while retaining a common factor. These finite unions
commute with closure. Helly on the product of the union state,
using one bounded disk of possible centers for compactness,
identifies the minimum uniform budget with the enclosing radius
of the positions. Its square is in the real cubic field, giving
degree at most six for the radius. The limit and this application
have written proofs.

## Independent registrations

In [`Registered.first_le`](../../TDCSG/CriticalRadius/ReducedPairTriples.lean)
every subset of up to three tests gets a tuple and a plane isometry.
Pulling back the tuple's disk enlarged by the tolerance gives a
common center for that subset. Helly supplies a center for the
finite transcript. The [finite thresholds](../../TDCSG/CriticalRadius/ProjectionHeightThreshold.lean)
use distinct affine frames, even if their values coincide at a seed.
The argument needs no injectivity of approximate coordinate choices.

Distance from the diagonal in the sup metric is the least enclosing
radius. Its maximum on the compact root must equal the first radius
when the model fits there. Convexly combining enclosing centers
shows that a segment through a maximizer has maximizing endpoints.
Thus an extreme maximizer exists even for a nonconvex root.
For two claimed sources $y,z$ in a single state, positive scales
$a,b$ would put $x+a(z-y)$ and $x-b(z-y)$ in the root. Their
convex combination with weights $b/(a+b),a/(a+b)$ contradicts
extremality unless $y=z$. Each source is itself extreme and the
independent variation condition passes to children by multiplying
scales. The resulting singleton projections justify the zero
exposing functional in `Discounts.mem`. A midpoint or circumcenter
then gives the squared radius in the common rotation field.

A universal triangle family fails the test over a countable field.
Fix the centered coordinates of an inscribed right triangle.
They define a compact extreme subset of the root, since the
diameter pins the center and strict convexity forces equality at
each contact. An extreme tuple in this subset realizes the same
distances in field coordinates. Varying the third point gives
uncountably many distances. Approximation to arbitrary accuracy
cannot avoid this obstruction by compactness.

## Projecting two decoders without conditioning

The [memory converse](physics-approximate-orbit.md#2-two-decoders-and-a-finite-overlap-bound)
uses the entangled target throughout. Truncating the physical
support of a purification costs arbitrarily little trace norm
uniformly over subsequent channels. A common phase on a finite
probe cancels between the two strings of every matrix unit.
For differing supports one unmatched letter averaged over a
fresh pool of size $D$ gives a vector of norm $D^{-1/2}$ even
when repeated. The subsequent uniform relabelling contracts the
averaged difference. A single joint injection across colours is
essential. Independent control of each colour alone cannot
implement this experiment.

After dephasing, the random permutation of the support can stay
hidden and the decoder can sample the remaining injection on
survivors. Linearity selects one pure component with small mean
deficit. Its reference marginal need not be uniform. Projecting
onto each decoder target after dilation and undoing the dilation
gives the required product marginals with traces at most one.
Use separate blank registers even if the erased sets are empty.
Expanding the sum of the two projected squared errors leaves the
nonnegative remainder $\|P(\Psi-u-v)\|^2$. This gives
[`testOverlap`](../../TDCSG/Physics/ApproximateOrbit.lean)
also when a decoder projection vanishes. The deficits are
subtracted once after summing the orthogonal event projections.

The hidden permutation register belongs to $X$. The subgroup
permuting missing letters fixes the selected $Y$ pointwise and
acts freely on the selected $Z$ strings. Its average on $XZ$
therefore preserves domination of the second marginal and can
be applied just to the second vector in the overlap. Apply
invariance on the conjugate column space before discarding any
zero-weight $X$ directions. The $H$ translates are orthonormal
because their $Z$ strings differ. Their common image has squared
weighted norm at most $1/(KH)$. The reciprocal weights in
`crossSlice` cancel pointwise. Summing gives the factor
$1/(K\sqrt H)$ per slice. The support pairs number at most
$4^k$ and the slices at most $k^c$. This proves the stated
average estimate without dividing by an event probability.
For fixed $m$ one can send the truncation error to zero on
a subsequence with fixed $k$.

With no symmetry the normalized nonzero projected vectors give
the same slice estimate with $H=1$. Their unnormalized overlap is
bounded by $\|u\|\|v\|\dim Z/K$. Cauchy–Schwarz against $u+v$
gives the claimed sum-of-fidelities bound, also for zero vectors.
For $2e\ge m$ complementary survivors can be decoded separately
on the identity word. Their two target projectors have product
norm $1/K$, giving $K\le(1-2\epsilon)^{-1}$ without matching.

## Uniformity and the code

For $2e<m$, write $\gamma=1-2e/m$. The baseline bound handles
$\gamma u$ bounded in either converse regime because
$\gamma\log(C/\gamma)$ stays bounded. In the typical regime
the number of wholly retained low-multiplicity letters has
variance at most its mean by negative covariance. With
$u=kQ/m$, $\gamma u>16$ makes this mean diverge uniformly.
The factorial saving follows from
$\ell/\sqrt{1+\theta}\ge Q$, equivalently
$2\sinh(x/2)\ge x$ at $x=\log(1+\theta)$, with the zero case
by continuity. In the rare regime $v=\min(1,w/e)$ gives
$\ell v\le Q_*\le2\ell v$. At $u=k\ell v/m$ and
$\gamma u>128$, rounding down the selected count still leaves
at least $\gamma um/(64\ell)$ letters. Their total multiplicity
is at most $cv/16$. The retained mass is at least $\exp(-ev/4)$,
and $ev\ge(\log 2)m/\ell$ in this regime. This dominates twice
the tolerance, with logarithmic cost $O(m)$, even at zero error
using $v=1$. In each regime the factorial saving absorbs the
excess logarithm uniformly.

The gain over exact transmission exceeds every constant times
$m$ precisely under the stated two limits when $e/m$ stays
bounded strictly below half. Indeed $Q_*/\ell$ is the minimum
of one and $\log(1+\theta)/\theta+w/e$ for positive loss and
error. For $e/m=3/4$, one orbit and fixed positive tolerance,
both limits still hold but $K$ stays bounded. For $b=m$ the
integral may be less than one. The lower bound $2\log(3/2)$
for $2e<m$ justifies the rounding constants. At $e=0$ or
$\epsilon=0$ the construction uses $Q_*=\ell$.

In the [exact branch](physics-approximate-orbit.md#4-a-common-inner-space-and-an-exact-endpoint)
the total count of each chosen label is fixed, so common phases
cancel and equal erased strings force equal survivor counts.
Measuring survivor support preserves all matrix units. Random
injection back into the alphabet has the law of inverse motion
followed by uniform relabelling on this measured support.
A coloured pattern on the survivors has at most $k^e$ extensions
by naming missing blocks in order of first appearance. Distinct
retained columns then have zero erased cross terms. Within a
column the bra fixes every block meeting the survivors. It can
permute labels on entirely erased blocks within colours, which
the erased pattern identifies by their full size. This proves
linear dependence of erased marginals on the pattern indicators.
The affine partition argument uses $(r-1)(d+1)+1\le N$ choices.
A nonzero nearest point needs at most $(r-1)(d+1)$ of them on
its supporting face, leaving one replacement that strictly
decreases the distance. Equal convex averages give equal erased
states and exact decoding. If padding leaves $n\le2e$, then
$c<q$ and dimension one already meets the logarithmic estimate.

For $Q_*<\ell$, the good columns may differ between cuts.
The equal erased list fixes bra labels on all touched blocks,
even fully lost ones. Thus the survivor row sum uses only
$\prod_i h_i!$ free assignments per completion. The sign variance
uses the survivor marginal purity through the cross-matrix
identity. The [sign lemmas](../../TDCSG/Physics/ApproximateOrbitSigns.lean)
supply at most two orderings per unordered pair. Multiplying
the purity bound by $K_0k^e$ costs at most $\exp(-30m)$ before
the square root. Average the good errors over one common array,
then restore the omitted columns separately. This gives
$$
 d=O\big(\exp(-(15-\log 2)m)+\exp(-64w-a m/\ell)\big)
   =o(\exp(-20w))
$$
for an absolute $a>0$, since $w<m/2$. Schmidt correction stays
inside the partition space by $K_0\le D$. The square-root
purifications of the corrected marginal and its product target
have squared distance at most $d+2\sqrt d$. Matching row Grams
extends to a decoder isometry after padding. Thus the entangled
deficit is $o(\exp(-10w))$.

For each successive subspace vector at least $K_0/2$ dimensions
remain. The variance bound $8/s$ in dimension $s$ and the union
bound give failure probability at most $16\cdot2^m\exp(6m)/K_0$,
which tends to zero for $K_0\ge\exp(10m)$. Orthogonality to all
earlier deficit images makes the simultaneous compressions
diagonal. The resulting bound on squared distance of isometries
persists under tensoring with the identity. Its square root gives
half diamond error $o(\epsilon)$ uniformly. The cut selects its
decoder only after the common code and decoder family are fixed.
Approximate doubling for unflagged faults is still open.

## Finite controls and replay

I enumerated all 64 cuts on three pairs of positions, grouping
labels by colour counts $(3),(2,1),(1,1,1)$. This gave 15, 45
and 90 columns respectively. On all 662,400 ordered cut and column
matrix units I checked the erased cross terms for differing survivor
patterns, equality of erased marginals within each erased pattern,
the purity identity and uniform reinjection after moving labels
to $7,5,3$. I checked the row bounds for each $0\le h\le3$ and
summed all sign arrays on two pairs for all 16 cuts and reference
dimensions one through three.

For binary tags a vanishing four-word sum forces a parallelogram.
Two independent sides have a nonzero two-coordinate minor, giving
a nonzero quadratic tag sum. Enumeration through eight bits found
no repeated unordered pair sum within any length among 43,435 pairs.
This checks the proposed four-wise independence construction.
Efficiently selecting a successful seed remains open. I checked
221,445 containment covariance inequalities with exact binomial
ratios through 36 slots. Numerical controls included 25,570
parameter tuples and separate large-$\ell$ checks of the tail
bound when $q\le\ell$. The general estimates above are written
proofs.

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(rg --files TDCSG -g '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean --run scripts/critical-radius/ReducedPair.lean
caffeinate -i lake env lean scripts/physics/ApproximateOrbit.lean
~~~

The integrated library and 23 example modules built in 11,842 jobs
with 20 existing unused-tactic warnings in the eightfold and
twelvefold files. All 4,654 self-tests passed. The engine reported
zero errors on 16 animations and no labels closer than three pixels.
Both [bridge](../../scripts/critical-radius/ReducedPair.lean) and
[memory](../../scripts/physics/ApproximateOrbit.lean) replays passed.
Fresh clients imported the two module pairs, `TDCSG.Physics`
and `TDCSG` separately. They tested turns, re-encoding, negative
direction scaling, the empty model and unit budget at $(7,14)$,
the conditional field conclusion there, overlap and weighted slice
bounds, reversed and unpaired sign products.

Use the [empty-environment recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with the [public root kinds](referee-report-walls-star.md#reproducing-the-replay)
and this selector.

~~~lean
  let selected (m : Name) := [`TDCSG.CriticalRadius.ReducedPair,
    `TDCSG.CriticalRadius.ReducedPairTriples, `TDCSG.Physics.ApproximateOrbit,
    `TDCSG.Physics.ApproximateOrbitSigns].contains m
~~~

All 43 public roots passed `#check` and `#print axioms`. I matched
26 theorems and 17 definitions by name and kind. Lean 4.36.0
accepted the 399,451,694-byte export from an empty environment
with its default kernel. The closure contained 43,910 theorems,
11,195 definitions, 1,000 inductive types, 1,102 constructors,
1,002 recursors and two opaque constants. The only axioms were
`propext`, `Classical.choice` and `Quot.sound`.
The four modules and two scripts contain no proof gaps, native
decision shortcuts or new axioms. I parsed the eleven project
roles, checked 597 local links including 90 anchors across the
index, guides, papers and review, and verified the portable goal
byte for byte.
