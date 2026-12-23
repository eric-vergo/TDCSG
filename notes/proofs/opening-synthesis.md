# What a disk record determines

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

A fivefold orbit with forty sites admits a particularly strong observation.
Try **every finite word**. Record which disks fire at every step and
which words end at the same site. At radius $62/25$ a whole ball of
seeds gives the same answers. Yet the radius at which the orbit becomes
infinite ranges over an interval of length $1/500$.

There is also an experiment in which **one real number** suffices.
For any rational $0<u<1$, the real part of the series of a Dirichlet
character with weights $u^j$ determines the whole row up to complex
conjugation. If the level is chosen to be the least common
multiple of the disk orders, the reading decides the following
question. For every bound, can one choose a pair of words whose
least placement radius exceeds the bound and whose golden track
at a specified phase requires the rim at exactly its first two
steps? The words may depend on the bound. The same reading can
leave the dimension of the rotation field undecided.

The distinction is which inputs an observation identifies. A quantity
is determined precisely when it is constant on every class of inputs
with equal records. We use that test first for points and arithmetic
data, then for word costs, lost ticks and information retained by a
quantum channel. Statements with Lean declarations use the linked
definitions. The all-word consequence below is a written deduction.
We distinguish finite replays from general theorems.

## A fixed record and a moving threshold

Use centres $-1,1$. A forward turn rotates clockwise through $2\pi/n$
inside the chosen closed disk and fixes its exterior. Allow inverses.
For equal orders write $O_r(z)$ for the closed orbit and
$O_{<r}(z)=\bigcup_{s<r}O_s(z)$ for strict access. Every strict path
has a common smaller radius, since only finitely many turns are needed.
Here $T(z)$ denotes the first radius with an infinite closed orbit
**from this seed**. The thresholds for existence somewhere and for
infinitude throughout the union are separate
[global questions](../supercritical-radii.md).

Put $\varphi=(1+\sqrt5)/2$, $\zeta=\exp(2\pi i/5)$ and
$[a,b,c,d]=a+b\zeta+c\zeta^2+d\zeta^3$. In the chart
$q=\varphi^6 z/(1-\zeta)$ take the prescribed vertex $[-3,6,8,4]$.
Its physical coordinate $y$, the displacement $v$ and the radius $R$
are
$$
y=(1-\zeta)[-55,-2,-32,-36],\qquad
v=[-96,11,-68,-46],\qquad R=|v|=\sqrt{14753-9114\varphi}.
$$

**Local theorem.** For every complex $h$ with $|h|\le1/1000$ put
$z=y+h$, $x=\zeta^4h$ and $t=|v+h|$. At order five,
$$
\begin{aligned}
z\in O_r(x)&\iff r\ge t\iff O_r(z)\text{ is infinite},\\
z\in O_{<r}(x)&\iff r>t\iff O_{<r}(z)\text{ is infinite}.
\end{aligned}
$$
At equality $|O_{<t}(z)|=40$. Exactly one site and centre in that
strict orbit meet at distance $t$. Thus $T(z)=|z-(y-v)|$ throughout
the closed ball. Its levels are circular sections and its image is
$[R-1/1000,R+1/1000]$. Only at $h=0$ is the other endpoint $x$ the
origin. See [PinGerm](../../TDCSG/Walls/PinGerm.lean),
[the forty-site certificate](../../TDCSG/Walls/PinGermBarrier.lean)
and the [geometric proof](walls-pin-germ.md).

**Why the entire symbolic experiment misses this interval.**
At $s=62/25$, index the forty sites by the paths in the certificate.
An index with unperturbed position $p$ and accumulated rotation
$\zeta^j$ has position $p+\zeta^jh$. Distinct indices stay distinct.
For either forward letter the finite check gives three cases.

1. A test with initial squared distance at most $6.1$ still succeeds,
   since $\sqrt{6.1}+0.001<s$. The next index is fixed by the table.
2. An initial distance at least $2.5001$ remains greater than $s$.
3. The unique exceptional test costs $t\ge2.489>s$.

In the last two cases the index stays put. Every listed path fits at
$s$. The same two labelled permutations and the same two membership
bits per index therefore describe every seed in the ball. Inverting a
permutation gives the inverse letter, with the same disk test. Induction
on words proves the claim for all activation histories. Distinctness
of sites proves it also for all endpoint equalities. Even an adaptive
choice of words sees this same table. Metric coordinates would reveal
more. This deduction uses the checks, paths and separation in
[PinGermBarrier](../../TDCSG/Walls/PinGermBarrier.lean).

At $t$ the exceptional left turn becomes available. A common word
of 103 signed turns reaches $x$ from $z$, with the seventh turn using
that contact. Infinitude at zero from $\sqrt{3+\varphi}$ transports
to $x$ by radius $\sqrt{3+\varphi}+|h|<t$. The certificate proves
optimal **radius**. It supplies an upper bound on word length.

This resolves a missing vertex in the [marker experiment](walls-marker-annuli.md).
At squared radius $3+\varphi+1/100$, 198 of 312 prescribed vertices
in $13<|q|\le22$ appeared by depth 151 and another 114 were still
absent at depth 361 in the finite replay. For this particular vertex
`pin_notMem_training_orbit` rules out every depth. Neither membership
of a finite list nor the selection of a four-window target proves a
global Penrose tiling on an orbit.

**One target sets the price for the whole list.** The
[rooted tree](walls-target-tree.md) joins all 312 distinct marked
vertices to zero at $R$. Its links cost at most twelve signed turns
each, totalling 1,694. The pin belongs to the list. Its own threshold
therefore supplies a sharp lower bound on the common radius. The
entire list is accessible under closed tests exactly for $r\ge R$
and under strict tests exactly for $r>R$. The kernel checks the
window, the annulus and each link. A separate executable compares
the list with the full filtered crop.

![The 312 targets, a spanning tree and the forty-site opening](../figures/physics/fivefold-opening.svg)


## What survives an unknown character level

For a Dirichlet character $\chi$ at positive level $N$ define
$$
A_u(\chi)=\operatorname{Re}\sum_{j\ge1}\chi(j)u^j,
\qquad u\in\mathbb Q,\quad 0<u<1.
$$
This is an ordinary generating function with geometric weights.
The experiment assumes its exact real value. It makes no claim about
a Dirichlet $L$-function.

[FullTrace.rational_series_eq_iff](../../TDCSG/Continuation/FullTrace.lean)
gives $A_u(\chi)=A_u(\psi)$ exactly when the rows on natural indices
coincide, or one is the complex conjugate of the other **throughout**.
The characters may have different positive levels, arbitrary orders
and either sign at $-1$. The zeros are part of the row.

Why does the difficult value $u=1/2$ allow only one orientation?
The [odd-order proof](holonomy-odd-trace.md) uses signed tests with
frequencies coprime to a common exponent. Reflection of a period
constrains binary carries. In the [unrestricted proof](holonomy-full-trace.md)
the tests vanish on zero and twelfth roots, and a single projected
digit can have additional rivals. For a primitive fifth root $z$ the
tests at exponent 60 tie on $z$ and $-z^2$. Their fourth powers
separate. Multiplicativity supplies the extra indices. For
$D(z)=z+\bar z$, the identity
$$
D(z)D(w)=D(zw)+D(\bar z w)
$$
recovers missing traces using a value outside the small alphabet.
Traces of products fix the relative orientations. The opposite-sign
carry argument forces the small alphabet, treated separately by
[TwelfthCarry](../../TDCSG/Continuation/TwelfthCarry.lean). This
explains why the collision of two projected digits does not extend
to a collision of inequivalent rows.

**Which level data are determined?** Write $\mathcal P(N)$ for the set of
primes dividing $N$. At each allowed weight, a function $f$ of the
positive level is determined by the reading uniformly over all
characters if and only if
$$
\mathcal P(N)=\mathcal P(M)\quad\Longrightarrow\quad f(N)=f(M).
$$
Indeed, for prime $p$, the condition $\chi(p)=0$ says exactly
$p\mid N$. Conjugation preserves this test. Conversely the principal
character is the indicator of integers coprime to its level, so equal
prime sets give identical principal rows. This proves both directions
of [OpeningSynthesis.level_invariant_iff](../../TDCSG/Continuation/OpeningSynthesis.lean).
The quantifier over all characters matters. The converse uses one
witness pair for each pair of levels.

For example, the principal readings at 5 and 25 agree even though
their rotation fields have degrees 4 and 20 (`five_twentyFive`).
Precision is a third question. For inequivalent rows at half weight,
let $d$ be the algebraic degree over $\mathbb Q$ of the **difference**
of real readings. The [norm estimate](holonomy-reading-norm.md) gives
$$
|A_{1/2}(\chi)-A_{1/2}(\psi)|
\ge \operatorname{lcm}(2^N-1,2^M-1)^{-d}.
$$
The principal rows at 1 and prime $p$ differ by $1/(2^p-1)$ in
absolute value. No fixed positive gap works at unbounded levels.

## Two applications to the disk orders

The links here require an **external choice of character level**.
No character is inferred from an unlabelled disk orbit. Given orders
$m,n>1$, write $P=\operatorname{lcm}(m,n)$ and $G=\gcd(m,n)$.
Let $\psi_P$ be any row explaining a reading taken at level $P$,
possibly represented at a different level. Define $\psi_G$ likewise
for a separate reading taken at level $G$.

### Mechanical words and the cost of their spelling

Use the lower mechanical bit
$\lfloor x+(i+1)a\rfloor-\lfloor x+ia\rfloor$ for irrational
$0<a<1$. Each bit selects one of two fixed words of signed disk
powers. Each block must be active, even if its exponent is zero.
Require infinitely many distinct endpoints. By
[Sturmian.mixedTracks_iff](../../TDCSG/CriticalRadius/SturmianPlacementMixed.lean)
such a pair exists at some radius for any given phase exactly when
$a\in\mathbb Q(\zeta_P)$. This is a field membership test. Orders
5 and 12 both give degree four and exponent two in the
[endpoint count](../../TDCSG/Physics/FiniteFreedomPacking.lean),
yet $a=1/\varphi$ belongs only to the former field.

For that slope and **any real bound** $B$, the following are equivalent.

1. There are two words each having zero signed totals at both centres
   and a least placement radius $r_*>B$ common to every phase.
   At phase $1-a$ a minimizing track requires the rim in exactly
   the words numbered zero and one.
2. $5\mid P$.
3. $\psi_P(5)=0$.

These are [goldenTwoRims_iff and goldenTwoRims_iff_zero](../../TDCSG/Continuation/OpeningSynthesis.lean).
Necessity follows from the field test and
[alpha_mem_iff](../../TDCSG/CriticalRadius/SturmianSlope.lean).
For sufficiency choose translations $ah,(a-1)h$ with $h\ne0$ and
zero signed totals. In execution order, the second followed by the
inverse first translates by $-h$. Repeat this excursion and retrace
it, appending the loop to the second word and prepending it to the
first. The loop changes neither global translation nor signed totals.
With $k+1$ outward copies the same centre must be tested at two
points $k|h|$ apart, forcing a cost at least $k|h|/2$.

The [two-contact proof](critical-sturmian-two-rims.md) shows that
at a minimizer the loop itself reaches the new cost and is sampled
twice across the wrap. The
[mixed theorem](../../TDCSG/CriticalRadius/SturmianTwoRimsMixed.lean)
even preserves arbitrary original signed totals for any given
spellings of the two translations. The radius is algebraic, with
square in the common rotation field. Contacts count selected words,
regardless of the number of equalities within them. At five,
[rephasing](../../scripts/critical-radius/SturmianTwoRims.lean) gives a strictly
active track at that very minimum. An infimum over all spellings is a
different problem. The reversible excursion also leaves open what
shortest spellings can force.

The difference matters even with the starting point held fixed.
[PlacementSeedChecks.same_seed](../../scripts/critical-radius/PlacementSeed.lean)
gives such pairs at order five above any prescribed bound.
The initial point of the two-contact track already has an infinite
orbit at some smaller radius where **no** phase admits a placement
of those words. The first disk contains both endpoints of a segment,
with the seed strictly between them. Hence it still contains that seed
after a small decrease from a sufficiently large radius. See the
[argument for the seed and the signed turns](referee-report-golden-levels.md).

### Two kinds of parity on a finite register

Suppose two full disk cycles cover a finite register, meet at one
joint and avoid both rims. The [hinge theorem](physics-hinge-position.md)
and [position_iff and mask_iff](../../TDCSG/Continuation/OpeningSynthesis.lean)
give two tests.

| Request | Necessary and sufficient condition |
| --- | --- |
| Realize permutation $\pi$ on the sites | $\pi$ is even or $\psi_P(2)=0$ |
| Negate exactly the inputs in $S$ relative to a given word | $\#S$ is even or $\psi_G(2)\ne0$ |

A relative mask asks for equality on every spin fibre after negating
the input spinors at the indicated sites.
A commutator of two cycle powers gives a three-cycle through the
joint. These generate the alternating group. One even cycle length
supplies an odd permutation. For signs, a full turn fixes positions
and flips the active fibres. Both even orders impose a parity
constraint on a relative word. Equivalently, $2\mid P$ tests whether
**either** order is even and $2\mid G$ tests whether **both** are.
The [six-site example](../../TDCSG/Physics/HingeSpinExample.lean)
with orders 4 and 3 at radius two allows every permutation and
every relative mask.

A [written frame argument](referee-report-lifts.md) explains why
signs exhaust the freedom on this register. Fix a frame at the
joint. Transport it around each cycle, stopping just before its
return to the joint. Since the two cycles share only the joint,
each site gets one frame. A move along a cycle preserves the
chosen frames except on the closing edge, where a full rotation
contributes a minus sign. The inverse moves obey the same rule.
Two actual words inducing the same permutation must therefore
differ by signs on the registered fibres. The statement concerns
the restriction to this register.

## What one word has to do

A signed integer power of one generator counts as one block, whatever
its exponent. Three experiments illustrate how a cost depends on the
number of simultaneous constraints.

* **One assignment.** At orders $(8,8)$ take $k\ge1$ distinct labelled
  inputs and disjoint pools of $D\ge1$ targets each, in one correction
  class in the open radius-$1/10$ patch around zero. For every assignment
  require one common word of at most $B$ blocks, preserving the spin
  coordinates of the chosen frames. The word may change between
  assignments. At fixed positive disk radius the
  [two counts](registered-synthesis.md#how-many-targets-can-one-word-serve)
  require $3D^k+4\le7^{B+1}$ and $25D\le(8B+7)^2$. The first counts
  planar actions on the whole list. The second holds one input fixed
  and packs its reachable targets.
* **Two registrations.** At radius two, orders $(4,2)$, swapping ticks
  2 and 3 on a square at either $-\pi/4$ or $3\pi/4$ alone costs seven
  blocks. The [shared word](../../TDCSG/Physics/SharedClock.lean) costs
  ten and forces $(0\ 1)(2\ 3)(4\ 5)$ on four ticks and two auxiliary
  sites. Here the right move acts by two transpositions. The one-joint
  hypothesis above fails.
* **A prescribed lift.** On this square every lift with the prescribed
  permutation differs from the reference word by a unique even sign
  mask. All 32 occur at the same ten-block optimum
  ([relativeSpin_existsUnique and relativeSpin_optimal](../../TDCSG/Physics/SharedClockSpin.lean)).
  Insert full turns into existing blocks. Pulling their active sets
  back to the inputs by the blocks executed first gives five independent
  masks. For example, editing indices $0,2,4$ in multiplication order
  flips just $\{0,5\}$. Individual turns can increase while the number
  of blocks stays fixed.

An [independent finite enumeration](referee-report-lifts.md) computes
all 3,840 signed actions on the six sites. For each of the 18
permutations whose shortest words cost at least eight blocks, all 32
lifts cost the same as the permutation itself. At seven blocks only
six of 24 permutations have that property. Below seven every permutation
has some more expensive lift. One can ask which spaces of masks the
different shortest words supply and how their union fills out the lifts.

The distinction between one path and many links matters in the
fivefold chart as well. A tree joining prescribed vertices can route
through distant labels. A bound on the length of each link gives
neither the same bound from the root nor a local move between
neighbouring vertices. A test of local transport must prescribe the
displacement and check every intervening disk.

At $R$, for the 543 requests $q\mapsto q+2\zeta^k$ within the list,
$0\le k<5$, the [individual distances](walls-target-edges.md)
are between 45 and 63 signed turns. For three parallel requests,
a word with every letter active on every start costs 45, 45 and
46 turns on the three pairs taken separately. Serving all three
costs 183 turns. If a letter may leave some sites fixed outside
its disk, the cost falls to 52. In the shorter word the first
two sites skip positions 30 and 38 while the third skips 28, 29,
31 and 39. Lean verifies both positive replays on the physical points.
The shortest lengths are computational results.

**Can enough extra turns always solve the problem?** For a
[second triple](walls-active-trap.md) the answer is no. Each pair
has a word of at most 51 turns spelling exactly the requested
translation on the full plane before disk tests. The simultaneous
active component has just 21 ordered triples. It misses the
destination for every $R\le r<5/2$. Throughout this interval
a 62-turn word succeeds in the piecewise system. Every solution
must include a turn that moves one point while another is strictly
outside the disk. This is a Lean separation between two notions
of control. The controller selects one word, and the disk tests
decide which letters each site actually experiences.

## A lost tick and an unknown phase

Let $L>0$ count scheduled ticks, including the missing one. Each
candidate loses one original reading at an independently chosen
$d\in\{0,\ldots,L-1\}$. Every turn still occurs. Survivor $j$ comes
from tick $j+[d\le j]$. Allow $t$ substitutions in each explanation.
Two explanations admit a common received record exactly when the
aligned $L-1$ bits disagree at most $2t$ times.

**Hard disks.** The [radius-two bank](../../TDCSG/Walls/DeletedPulse.lean)
ranges over $3\le n\le K$, phase $b$ and widths
$\lfloor n/3\rfloor\le w\le\lceil n/2\rceil$.
The bit tests $(i+b)\bmod n<w$. The placement theorem reads the
closed right disk along a calibrated left orbit. The combinatorial
threshold ranges over the entire stated bank.

With no substitutions the sharp duration is
$3K-\lfloor K/3\rfloor-1$ for $K\ge6$. Three changes in the same
direction span at least $2m-1$ ticks on an order-$m$ survivor.
Seeing them within $2n$ excludes every $m>n$. The endpoint case
in which a final loss removes the third change uses two full
bracketed runs instead. The [three-edge argument](walls-three-edges.md)
also gives the sharp adjacent-order obstruction. For instance, at
$L=20$, $(n,w,b,d)=(7,2,1,0)$ and $(8,2,3,7)$ both leave ones
exactly at $5,6,12,13$. If the original indices were known,
tick 5 would still distinguish the candidates after masking 0
and 7. [Physical collision](walls-deleted-pulse.md)

| Hard cutoff | Scheduled lengths starting at $t=0$, before the tail | First $t$ with persistent $8t+13$ |
| ---: | --- | ---: |
| 8 | 21, 28, 35, 38 | 4 |
| 9 | 23, 32, 39, 42, 48 | 5 |
| 10 | 26, 35, 44, 47, 53, 56, 62 | 7 |

The [eight-order law](../../TDCSG/Walls/DeletedThreshold.lean),
[finite tables](../../TDCSG/Walls/ThreeEdgesTable.lean) and
[tail theorems](../../TDCSG/Walls/ThreeEdgesTail.lean) count
$8t+12$ survivors in the tail. At nine and ten, the upper adjacent
pair controls the early positive budgets. Later the four/eight
collision persists after the new orders separate. A proof for larger
cutoffs needs to keep both original loss positions independent.

**Smooth clocks.** In [logistic coordinates](../../TDCSG/Smoothing/SlowResonanceLogistic.lean)
the centres are $0,1$. Observe the closed unit disk from a circle of
radius $2\cos(9\pi/25)$ about zero. At orders 3 and 6 the calibrated
speed factor $3(1+\delta/8)/4$ gives respectively $p=4,8$ in
$$
\left[\left\{\frac{x+i(1+\delta/8)}p\right\}\le9/25\right],
$$
where braces denote fractional part. Each candidate chooses its own
real phase $x$ in tick units. With $t=3$ and $|\delta|\le1/10$,
[DriftBands.classification](../../TDCSG/Smoothing/DriftBands.lean)
gives eight different durations on ten intervals. Immediately left
of zero, at zero and immediately right they are 40, 37 and 39.

**Exact comparison.** For this whole drift range and $t=3$ the
hard bank through eight agrees with the smooth pair on whether
separation is possible **for every positive duration** exactly when
$$
-8/225<\delta\le-24/875.
$$
Indeed agreement at 37 and 38 forces the smooth threshold to be 38,
and this is its full level set. At 40 ticks the smooth pair always
separates and the hard bank through nine still fails. See
[OpeningChecks.eight_iff and nine](../../scripts/continuation/OpeningSynthesis.lean).
This compares decision thresholds. It does not identify the word sets.

Four observations of the same smooth pair give different information.

* **A histogram.** At $\delta=-8/225$ and $8/175$ the least periods
  are respectively 225 and 175 for both orders. With matched initial
  angles, so the long clock uses phase $2x$ for short phase $x$,
  doubling the index permutes the odd period. All unordered hits
  agree. [RegisteredPeriod.matched_perm](../../TDCSG/Smoothing/RegisteredPeriod.lean)
* **Ordered survivors.** Independent phases still allow separation
  after one loss and three substitutions at 37 and 34 scheduled
  ticks respectively, hence 36 and 33 survivors.
* **Attainable words at original indices.** At 40 ticks the two
  complete word sets distinguish 13 drift classes. At $1/50$ and
  $24/925$ both thresholds are 39. Only the latter allows a long
  word hitting both 0 and 37. This is an existence test over phases.
  [Full language and endpoint conventions](smoothing-drift-bands.md)
* **Sets of attainable survivors.** Delete any one tick, at an
  unknown position, from each possible word of length 40. The two
  resulting sets of 39-bit words still distinguish **exactly the same
  13 classes**. Two observed hits $n$ positions apart must have come
  from a gap of $n$ or $n+1$. For ten tests the geometry of the clock
  rules out one of the two. On the short clock two hits at survivor
  distance two force the deletion between them. That locates the
  indices needed for a separate sign test. This compares entire sets
  of words, with no substitutions. [Proof](smoothing-drift-survivors.md)

This preservation of the classes depends on window length. Through
four ticks all calibrated drifts have the same intact word sets.
At **five ticks** the drifts $-1/10$ and zero have different intact
word sets, but their four-bit survivor sets agree on both clocks.
[DriftFirstMerge.first_merge](../../scripts/smoothing/DriftFirstMerge.lean)
proves this is the first such merger. The complete phase sets are
needed in both directions of the comparison.

An [exact computation with a written coverage argument](referee-report-survivor-probes.md)
also finds all thirteen classes after **two** losses at forty ticks.
It checks the drifts where two gate edges coincide and one point
between each consecutive pair. Within each open interval the labelled
edges keep the same circular order. Hence the attainable words, and
all deletions of those words, stay the same. A second [sweep over
lengths](referee-report-opening-synthesis.md) uses the intact-word
theorem to reduce the real interval to 25 rational drifts. Up to
forty scheduled ticks, one loss merges intact classes only at length
five, and two losses only at lengths five, six and seven. This wider
comparison is a computation.

![Two phase windows meet while the duration remains unchanged](../figures/physics/drift-bands.svg)

## Forgetting labels, repeating a query and hiding a route

In the clock comparison a known permutation aligns two complete
periods. Two other experiments place the permutation on different
parts of the observation.

### One permutation on both matrix axes

Compare the tables of $C_{49}$ and $C_7^2$ with the same positive
number $h$ of replicas. Use the rational mixture $Q=aP_R+bP_C+cP_D$
of projections for equal row, column or difference. A common hidden
permutation relabels the states on both axes. Write $p=abc$,
$s=a+b+c$, $E=a^2+b^2+c^2$ and $F=ab+bc+ca$.

The [anonymous graph theorem](../../TDCSG/Physics/AnonymousGraph.lean)
gives identical minimum degrees for invariant rational polynomials
and graph sums over distinct assigned states. If $p=0$, all tie.
Otherwise nine vertices are necessary and sufficient for the graph,
and the minimum degree is 16 for $s\ne0$ and 17 for $s=0$.
Identifying coincident vertices preserves loops and multiplicities.
On nine vertices every proper quotient ties. Thus for these two
tables requiring distinct assignments preserves the difference even
when it changes each sum separately.

For the nine-vertex doubling graph, only six permutations of the
original colouring contribute, each with coefficient 42. Its
normalized product-minus-cyclic gap and that of a repeated edge are
[exactly](../../TDCSG/Physics/FixedEdge.lean)
$$
\Delta=84p^5s,\qquad
\Delta_j=4116p^5
\begin{cases}
E & \text{on six column edges},\\
F & \text{on ten other edges}.
\end{cases}
$$
At $s=0$, $F=-E/2$, so repeating **any** edge repairs the cancellation
when $p\ne0$. Only the six column edges work for every such product
without a condition on $s$. For instance $(2,2,-1)$ gives $F=0$.
Multiplication by seven kills 7 elements in the cyclic table and
49 in the product table. Both groups have the same order, so prime
support alone misses that difference.

A [coloured query](../../TDCSG/Physics/AnonymousGraphQuery.lean)
instead chooses a projection and two addresses. One uniform random
permutation is held fixed throughout. Each answer is zero or
$1/(49h)$, so the indicator of an answer is affine in the entry.
Fixing a transcript also fixes all branch queries. Its probability
therefore reduces to coloured sums. Every adaptive transcript through
15 queries ties. A fixed list of 16 separates **in law**. A probability
gap gives no guarantee of success on a single draw. In fact the
[common-transcript bound](referee-report-tensor-cost.md) rules out
perfect identification through 49 queries. With equal priors it
puts the success probability at 16 queries below $2/3$. This is a
written bound. Exact queries of a mixed entry require a separate analysis.

### A permutation on one hidden route

The finite fivefold [marker replay](walls-marker-annuli.md) illustrates
the difference between asking which rows are distinct and which
predictions succeed. Nine bands of first arrivals gave 7,130 negative
targets. Adding two ports to 69 at the least retention budget reduced
conflicts from 113 to two and increased unmatched rows from 4,751 to
5,669. In the first band 328 sites gave 306 distinct full bare words,
308 after adjoining either short marked key, and 314 with the full
painted word. These samples contain no positive targets on which
to estimate sensitivity.

Now take the separate depth-93 bare crop. A route splits each row into
a lost label and a survivor. The receiver gets the packed survivor
without the route. A common output permutation could be undone by the
decoder. A permutation applied on only one route can change the
[exact recovery equations](../../TDCSG/Physics/CrossCell.lean).

On the 27-row model the paired lost labels have cell sizes
$(9,8,8,2)$ in order $00,01,10,11$. Keep both lost tables fixed.
On the minus route change just the last two packed labels from fixed
to exchanged. For every normalized pair of nonzero route amplitudes,
[SingleSwap.sharp_dimensions](../../TDCSG/Physics/SingleSwapExamples.lean)
gives **ten logical dimensions before the exchange and nine after**.
In each case eight columns use off-diagonal pairs. Two fixed $11$
rows can support separate balanced columns with $00$ pairs. The
exchange reduces them to a single reflected pair. Divide out the
nonzero route amplitudes on the branches for erased label 1.
The sum and difference of these **unweighted** branches have
rank at most nine. This forces them to vanish on any hypothetical
larger exact code, leaving at most the nine $00$ rows.

The [general rank bound](../../TDCSG/Physics/PairedLoss.lean)
requires injective splits, an aligned reflection on the surviving
core and a complete decoder. The [finite replay](physics-single-swap.md)
checks the crop data, including the pruning
$1069\to223\to47\to27\to27$ at bound nine. These executable checks
on 1,069 rows are separate from the Lean theorem on the explicit
27 rows. The general attainment argument for arbitrary reflected
diagonal orbits and the approximate bounds in that guide are written
arguments.

## A shared encoder is another constraint

Consider one isometry from a $K$-dimensional input into
$A\otimes B\otimes C$. Erase $A$ or $B$, retaining $C$ on both cuts. Feed in
half a normalized maximally entangled pair. Let $D_A$ be the joint
state of erased $A$ and the reference, $M_A$ its marginal on $A$,
and $x=\|D_A-\sigma\otimes I_K/K\|_1$. Define $D_B,M_B,y$ similarly
with target $\tau$. Both targets are arbitrary density matrices.
These errors use the **unhalved** trace norm.

Writing $c=\dim C$, the [common bound](../../TDCSG/Physics/JointTailClip.lean)
is $x+y\ge3-\sqrt{1+8c/K}$. Purity gives further information about
the actual outputs. For $a=\operatorname{tr}M_A^2$ and
$b=\operatorname{tr}M_B^2$ one has
$$
\frac b c\le\frac a K+\frac{x^2}2.
$$
The complementary state on $BC$ has the same purity as $D_A$.
Tracing out $C$ costs a factor at most $c$, and the difference from
the target has positive and negative parts of equal trace $x/2$.
Interchanging the cuts couples the two errors. For a qutrit in three
qubits the erased-reference state has rank at most four in dimension
six. A small first error forces concentration of the actual marginal.
Combining that constraint with the second cut yields
[JointTail.qutrit_root](../../TDCSG/Physics/QutritGap.lean),
$$
x+y\ge(\sqrt{401}-3)/21>81/100.
$$
At least one error thus exceeds $81/200$. This is a lower bound on
decoupling error for the specified reference input. The exact joint
minimum and a worst-case decoding guarantee do not follow.
If $y=0$, [the perfect-cut theorem](../../TDCSG/Physics/QutritPerfect.lean)
gives the exact minimum $x=(1+\sqrt5)/3$. The second erased qubit
must then be pure, leaving the encoder in a three-dimensional subspace
of the remaining four dimensions. If the unit normal to that subspace
has Schmidt coefficients $s,t$, the minimum over targets for this
encoder is
$$
\frac{1+\sqrt{5+8st}}3.
$$
A product normal attains the overall minimum. A maximally entangled
normal raises the minimum to $4/3$. The [fixed-encoder bound](../../TDCSG/Physics/QutritPerfectBound.lean)
includes the uniqueness of the optimizing target for each encoder.
See [the block computation](physics-qutrit-gap.md#if-one-cut-is-perfect).

For comparison, on **one nine-row reflection cell** with route
probabilities $p,1-p$ and $1\le K\le9$,
[ReflectionCost.minimum](../../TDCSG/Physics/ReflectionCost.lean)
gives the attained environment-reference error
$4\sqrt{p(1-p)}\max(0,K-5)/K$. Its environment contains the route.
It concerns neither the two cuts of the qutrit nor the capacity of
the full crop. Counting logical dimensions, trace error, signed
blocks and recording ticks separately is essential to these comparisons.

## What to test next

1. Move the fivefold seed until two candidate exits tie. Compare
   their distances and certify which exits actually lead to infinite
   components. This tests where a single distance stops determining
   the threshold.
2. For the golden pair, exclude repeated affine prefixes, keeping
   track of any prescribed turn totals as well. Can two contacts
   persist without the reversible excursion?
3. At forty ticks [nineteen losses](smoothing-drift-two.md) preserve
   the thirteen classes of survivor sets. Explain why the
   [one-loss sweep](referee-report-barriers-clocks.md) finds a merger
   only at five ticks through length 64. Test longer windows.
4. [Two basis states](../../scripts/reviews/OrbitFlagsReview.lean) identifying
   the hidden route restore dimension ten on the reflected 27 rows.
   Any nonzero overlap leaves the exact limit at nine. Determine
   the optimal approximate decoder at dimension ten.

## Independent checks

The [integrated review](referee-report-opening-synthesis.md) gives the
kernel replay commands for the [library declarations](opening-synthesis-roots.txt)
and [script theorems](opening-synthesis-scripts.txt). The topic reports
explain which results require a written argument or an exhaustive search.

| Question | Independent checks |
| --- | --- |
| Which words work on the fivefold patch? | [Threshold, spanning tree and shared motion](referee-report-fivefold-opening.md) |
| What does a character reading reveal? | [Recovery of the row](referee-report-full-trace.md) and [prime support and placement](referee-report-golden-levels.md) |
| When does a spin lift cost more? | [Hinges and the six-site register](referee-report-lifts.md) |
| Which distinctions survive a lost tick? | [Hard and smooth clocks](referee-report-edge-bands.md) and [attainable survivor sets](referee-report-survivor-probes.md) |
| What survives a hidden permutation or erasure? | [Anonymous tables](referee-report-tensor-cost.md), [route exchange and erasure bounds](referee-report-joint-memory.md) and [the perfect cut](referee-report-survivor-probes.md) |

## Replay

The [comparison module](../../TDCSG/Continuation/OpeningSynthesis.lean)
proves the prime-support and disk tests. The
[downstream checks](../../scripts/continuation/OpeningSynthesis.lean) prove the
clock comparisons, exercise both signs of the golden criterion,
test the six-site register and report the axioms of the selected theorems.

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG
lake env lean scripts/continuation/OpeningSynthesis.lean
lake env lean scripts/critical-radius/PlacementSeed.lean
lake env lean scripts/smoothing/DriftFirstMerge.lean
lake env lean --run scripts/plates/OpeningPlate.lean --check
```

The checked declarations use only `propext`, `Classical.choice` and
`Quot.sound`. The linked guides specify the separate finite replays.
