# Questions after recovering the Penrose windows

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Bob Hearn’s talk motivates the question of which geometric patterns a disk
experiment selects. The four-stage construction gives a specified observation
rule for the exterior model. Matching a photographed overlay would require
its scale, orientation, center and observation rule. [Motivation](../physics.md)

## 1. What is the least observer period?

For a field observer $c$, take $D$ and $b$ with $P(b)=D(c+1)/2$ as in
the [period proof](walls-observer-period.md). On labels projecting to
$Dz$, study the orbit under $T$ modulo $D$ of the unordered pair
$\{-b,(D/5)\Omega-b\}$. Look for periods that swap the two residues.
At the midpoint observer $c=0$, try $D=10$ and $b=\Omega$. The
candidate period is six, combining a sign change modulo five with a
return modulo two. Compare the window inequalities on each residue,
including all exact ties and both parities, before using the residue
orbit to predict a least period.

## 2. How many observer histories can be distinguished at finite resolution?

For observers $|c|,|d|\le1$, can a fixed $R,\varepsilon>0$ distinguish
every pair $c\ne d$ by some finite stage? Ask for a point inside the
radius-$R$ ball in one stage-$k$ pattern whose distance to every point
in the other stage-$k$ pattern is at least $\varepsilon$. For the
largest family distinguishable using stages $k\le N$, test the conjecture
of growth $\Theta(\varphi^{2N})$.

Use uniform bounded hits and seek uniform separation of the normalized
sets. Since changing the observer translates the whole pattern by
$(c-d)/(2\tau^k)$, try the first stage where this translation crosses a
small resolution threshold. For the lower bound restrict observers to a
small fixed subdisk so this first crossing occurs after bounded hits are
available. For the upper bound, use packing of observer
locations. This count would measure the resolution of observation
histories. Word complexity and arithmetic-clock return times would
require their own definitions and estimates.

## 3. What happens at singular shifts and with matching rules?

The generic construction identifies the four-window model with the
pentagrid and the one-sided observations select patches of its rhombs.
At zero shift the closed windows admit extra vertices.
Classify the choices at multiple grid crossings and determine which
tile patches occur in limits of nonsingular displacements. For each
selection that gives a rhomb tiling, ask which edge markings realize
the usual Penrose matching rules.
[Penrose observations](../walls.md#9-penrose-patches-from-four-observations)

## 4. Which jumps persist through other activation histories?

The universal all-active terminal-contact threshold for simple
middle-level walks is $2/\varphi$ with centers scaled by two.
One 17-switch word has discontinuity arcs on all 18 ring circles
below the threshold. At or above it the ordered ring tests block
the all-active terminal contact. Use the branch criterion to
classify which histories still give terminal-circle jumps, including
coincident circles and cancellations. For arbitrary walks, determine
when the initial block can be chosen to give a surviving jump.
[Sharp walk and scope](walls-deep-program.md) ·
[Persistence](walls-deep-persistent.md) · [Branch criterion](walls-branches.md)

## 5. What changes beyond the current switch model?

Find the exact observability cost at odd budgets, where the reference
center change in the upper bound no longer drops out by evenness.
For mixed orders and other fields, first compute the weight and residue data and
the dimensions of the internal projections, then seek the corresponding
length tests and observation windows.

## 6. How many tags does a bounded patch require?

Fix $r\ge2$ and restrict the input to the entire radius-$R$ disk, including
points between vertices. Minimize the alphabet size of a tag that, together
with the folded coordinate, identifies the input uniquely. Allow free
choice among valid charts. Compare this optimum with the cost for a
specified selector. In the latter case it is the largest fibre size,
since tags can be reused between fibres.

First seek bounds proportional to $R^2$ for fixed $r$. The doubled deep
vertices furnish many inputs but only a bounded number of possible
outputs by [finite displacement](walls-folding.md). Conversely, using
every relevant chart as a tag costs at most the number of centres in the
radius-$(R+r)$ disk. Sharpen both constants and test whether a limit exists.
For finite samples, allow each output a capacity equal to the number of
tags and look for a matching of inputs to their admissible outputs.
Determine when this finite criterion controls the full disk.

## 7. How much does a length bound change recovery?

At any positive radius and every fixed length budget $L$, there are
point codes in the disk union for all finite alphabet sizes. At fivefold
order and $r\ge S=2\sqrt{4-\sqrt5}$, the supremum of code diameters tends
to zero as $L$ increases, even for two sites. Below $S$ one two-site
code works at every budget. [Finite word balls](walls-finite-errors.md) ·
[Uniform diameter bound](walls-uniform-access.md)

Find upper and lower bounds on the largest code diameter as a function
of $L$ and $r$. Separately, fix an alphabet size and maximize the minimum
separation between error images of distinct logical sites. That measures
the tolerance of a coordinate readout. Which estimates are uniform in
$r$ near $S$? The off-diagonal equations concern collisions between
images of two sites. The diagonal equations concern $h^{-1}g$, whose
length is at most $2L$.

## 8. How close to the density threshold are stabilizer suborbits infinite?

Write $H_q=\{g\in G_r:gq=q\}$ and take distinct $p,q$ in the closed
disk union. At admissible equal orders, $H_qp$ has interior in its
closure at $r\ge100(\lceil4(T+10)\rceil+1)$, where $T$ is the
universal infinitude radius for the closed union. The uniform radius
$47{,}700$ suffices for every admissible equal order.
For $n\ge8$, the formula gives $4900$ since $T=2$.
At order ten $r\ge40$ suffices. The proof first
gives a fixed second target $b$ with first outputs dense in an open set.
The inverse of a word taking $q$ to $b$ agrees with an isometry on a
subball of that open set, so the interior survives for $H_qp$.
[General suborbits](walls-pair-general.md) ·
[Independent review](referee-report-walls-pair-general.md)

Whenever the closure of the orbit of $p$ has interior at equal order
$n>1$, a conjugated turn in $H_q$ gives at least $n$ images of $p$ for
any distinct $q$ in the plane. This includes the fivefold and sevenfold
closed density endpoints and radius two at all equal orders $n\ge8$. At eight and twelve it also applies from active sites
for $r>U$. At ten there are ten images from $U_{10}$ whenever $p$ is
active.
[Cone proof](walls-pair-cone.md) · [Annulus separation](walls-spin-kl-annulus.md) ·
[Tenfold conjugated turns](walls-phase-ten.md)

Can the tenfold bound be lowered to two? A test is to replace the
common shift by a legal path leaving enough room for the final midpoint
correction. At five, can every stabilizer orbit be proved infinite from
$S$, including contact? A finite-orbit escape test could start with
one conjugated turn and ask whether a second turn fixing $q$ carries
any point of the cycle outside it. Test separately whether infinitude
at a lower radius still comes with interior in the closure.

## 9. Can superposed codewords evade the point obstruction?

At order five, one-register point codes with an infinite site orbit
have at most two symbols. For two given distinct sites with one infinite
orbit, the Knill–Laflamme equations hold exactly when their stabilizers
agree. The question here concerns codes whose logical states can be
superpositions of site states.
[Point code theorem](../walls.md#29-three-sites-with-equal-stabilizers)

For finite support, the exact stabilizer average and its trace give
$k(k-1)>n d(d-1)$ when $k$ sites support $d\ge2$ orthonormal columns and
each off-site stabilizer orbit has at least $n>1$ images. The strict
bound requires at least six sites for a qubit at order ten from radius
two in the closed union. The same bound holds from $U_{10}$ for a list
of active sites. For an active list above $U$, the corresponding minimum
is five sites at eight and six at twelve.
[Support bound](walls-suborbit.md) · [Annulus review](referee-report-supercritical-annulus.md)

For arbitrary square-summable columns, the infinite-suborbit hypothesis
forces exact scalar compression of each site projection. A single net
of stabilizer permutations works for all matrix entries. This rules out
every nontrivial phase-free code on one register at the sufficient radii
in Section 8, including forty at ten, $4900$ for $n\ge8$ and the
uniform $47{,}700$ at admissible equal orders. For $0<r<T$ a common-syndrome ball gives a
continuum alphabet. The range $2\le r<40$ remains open for arbitrary
superpositions at ten. At the other admissible equal orders, determine
whether the obstruction starts at $T$ or at a higher radius.
[Exact permutation equations](walls-permutation-kl.md) ·
[General obstruction](walls-pair-general.md#consequence-for-one-register-correction)

Without infinitude, test whether the compatible averages at larger
supports still force a nonscalar compression. For approximate
correction, quantify the distance from scalars in terms of support
tails and finite word budgets.

## 10. Can one correct address erasure and an unknown word together?

For the three-register code, a placement correcting both errors exists
exactly at $0<r<S$. At $r\ge S$ a single nonzero conditional branch with
one site per logical basis vector forces the point-code obstruction.
[Joint correction](walls-joint.md)

Can a different code correct both errors at or above $S$ when logical
basis states remain superpositions in a single site register after
conditioning on a fixed address? The [binary code](walls-erasure-code.md)
uses several surviving registers. Test whether sums of amplitudes at coincident sites can satisfy
both the within-address and cross-address equations. A general
superposition obstruction in Section 9 would already apply to a
nonzero conditional branch as soon as its identity equation makes that
branch a scalar multiple of an isometry.

## 11. How large a square can fit at the critical radius?

At $R=\sqrt{3+\varphi}$ no assignment of the Penrose graph or the square
quadrant has both uniformly bounded edge words and uniformly bounded
multiplicity. Above $R$ the deflated codes even give two-sided bounds
on disk distance in terms of graph distance.
[Threshold and distances](../walls.md#21-bounded-turns-on-arbitrary-vertex-assignments)

For $J\ge1$ let $N(B,J)$ be the largest side length of a square admitting
an assignment at $R$ with budgets $B,J$. How fast does $N(B,J)$ grow?
For $B\ge1$ we have $N(B,J)\ge BJ$. In the infinite orbit of zero,
arbitrarily long shortest paths exist because word balls are finite.
Take one with successive vertices $z_0,z_1,\ldots$ long enough for the
following assignment on a square of side $BJ$.
$$
  f(i,j)=z_{\lfloor i/J\rfloor+Bj},\qquad 0\le i,j<BJ .
$$
Each site is used $J$ times. Horizontal edges cost at most one turn
and vertical edges cost $B$. At $B=0$ the grid must be constant and
$N(0,J)=\lfloor\sqrt J\rfloor$. Can the linear lower bound in $B$
be improved by using more of the orbit?

For an upper bound make the tolerance and the gap between cuts explicit.
Use the product of the two squared projection norms of a nonzero
weight-zero difference, a positive integer, to bound its physical norm
below. Use Fibonacci approximants to control the gaps at that tolerance.
The count of all short permutations may be very wasteful. Try counting
possible preimages of one forbidden point by their frame labels instead.
[Cut budgets](walls-portal-count.md) · [Critical square obstruction](walls-portals.md)

## 12. Can escaping words fix almost every point eventually?

For $r\ge S$, the fivefold group action on normalized area is
[weakly mixing](walls-weak-mixing.md) and has
[no spectral gap](walls-golden-modes.md). This includes $r=S$, where
the eight exceptional strict seeds form a null set.

Look for a sequence of distinct disk group elements whose moved sets
have positive, summable probabilities. Almost every point would then
be fixed by all but finitely many elements of the sequence. In
particular the correlations of a nonzero mean-zero bounded function
with its own pullbacks would return to its squared norm along this
sequence. Can one prove this throughout the weak mixing range?
A long word alone does not certify escape from finite subsets of the
group. Test for distinct actions on positive-area patches.

The fivefold quarter-target problem has reciprocal bounds. For
$0<\varepsilon\le 1/4$ and $r\ge\sqrt{24-11\varphi}$, the shortest signed
word taking zero into the open $\varepsilon$-ball about $1/4$ has length
$m$ with $1/36\le \varepsilon m\le44\sqrt5$. The planar problem asks for
a comparable bound in two independent directions on a common neighbourhood.
[Fivefold word-length proof](walls-golden-cost.md)

## 13. How much regularity can a one-site encoding have?

The [Borel one-site theorem](walls-plane-fold.md) supplies an orbit label
for each nearest-vertex displacement, with uniform edge words exactly
above $R$. The [two-site encoding](walls-plane-pair.md) has an affine
displacement coordinate and a uniform error bound on its recovery.
Both versions use the same Borel choice at ties. The one-site embedding
has null image by the disjoint translates argument.

Every Borel embedding into the closed disk union separating distinct
residuals into different orbits has null image for fivefold $r\ge S$,
including equality. More generally the result holds for mixed orders
and radii when every encoded point has infinite orbit. A measurable
countably valued address makes each image fibre a partial transversal.
Assign each point of its saturation to the first translate covering it.
Pulling those disjoint pieces back gives a measurable count of distinct
images, even for varying stabilizers. [Orbit area](walls-transversal-area.md)

Below $S$, can an embedding use the finite-orbit region to have positive
area while realizing bounded vertex-edge words and putting equal residuals
in a common orbit? For each residual, compare the size of its input fibre
with the size of its assigned orbit. The nearest-vertex rule gives infinite
fibres for all displacements of sufficiently small norm. At ties the
global enumeration can affect which translated vertex cells contribute
to a fibre. [Nearest addresses](../../TDCSG/Walls/PlaneFoldAddress.lean)

For the explicit [line construction](walls-transversal.md), formalize
failure of continuity on every open displacement disk. On a circle in
the disk compare the line coordinates at antipodal points. A continuous
difference would change sign on a semicircle and vanish somewhere,
contradicting injectivity. For a general null-image embedding, formalize
the corresponding planar obstruction on any open patch where the map is
continuous and injective.

## 14. Does disk validity force extra turns for a deflated unit step?

For the translation $2E\tau^n$, record the signed phase changes on the
five cyclic phase edges separately for turns about each centre. Test
whether the right-centre counts recover the coefficients of $\tau^n$ up to
a cyclic shift, sign and the addition of a constant vector. The left-centre
counts must compensate for these changes up to the net winding number.
Minimize the two sums of absolute counts by subtracting a median. With
$\tau^n=(-1)^n(F_{n-1}-F_n\tau)$ for $n\ge1$, this suggests a sharper
lower bound of $2F_{n+2}$ for the unrestricted length. At depth 16 the
candidate lower bound is 5,168 turns. The 5,545-turn word in the review
exceeds it by $F_{14}=377$. Determine whether disk validity forces any
of that gap, and whether a shorter valid word can work on the full
allowed ball of starting points.
[Explicit word](referee-report-walls-star.md#independent-examples)

## 15. Can one common word move two registers independently at equality?

**Yes.** At $r=R$, a word of at most 24 letters advances any chosen
index while fixing the entire opposite interval. The same construction
in reverse roles gives the other grid direction. It yields a Borel
two-site encoding of the plane with at most 288 letters on Penrose
edges at equal residual. The threshold for all three constructions is
$r\ge R$. [Critical tracks](walls-paired-chord.md) ·
[Penrose edges](walls-paired-penrose.md) · [Plane encoding](walls-paired-plane-fold.md)

**How short can the common words be?** Here are improvements to check
in Lean. The three wrapped words end in `BBB`. Replacing these letters
by `bb` preserves the order-five permutation on both sites, bringing
the bound to 23. The signed fifth-root directions $d$ satisfy
$\lceil 3|\Re d|\rceil+\lceil 3|\Im d|\rceil\le5$. The interlacing
of positive and negative indices doubles this to at most ten steps,
giving 230 letters. Extend the tracks to integer indices by the same
fractional-part formula, returning to index zero by inverse words
when needed. Dropping the interlacing would give 115.

Try scale $7/3$ in place of three for a bound of $4\cdot23=92$.
The cells have diameter $3\sqrt2/7<\tau$. To prove separation by
$\tau$, take vertices less than one unit apart. Any tile covering
their midpoint contains both vertices by
[separation from a tile](../../TDCSG/Walls/RhombStar.lean) applied
twice. Its shortest possible diagonal is $\tau$. Finally check the
coordinate ceilings at this scale. They sum to three for a horizontal
edge and at most four for the other directions. Seek lower bounds
for both the track control and the unrestricted choice of encoding.

## 16. Is the deflated cloud coarsely dense in its own orbit?

For fixed $r\ge S$ and a working depth $n$, is there a uniform number
of turns from each point of the orbit of $-E$ to some $C_n(p)$ on a fixed
Penrose side? Try [uniform access](walls-uniform-access.md) into the
open region with strict moves, accounting for exceptional strict orbits
at $S$. Correct the rotational factor of the arriving affine word before
comparing its translation to the deflated module. In physical coordinates
choose a nearby vertex by the covering bound. Check whether the remaining
differences are bounded in both projections, hence finite after fixing
the label ambiguity. Each such difference would still need a bounded
actual word on the required starting region.

## 17. Which spin phases survive one known erasure?

For a fivefold [spin lift](physics-spin.md), the phase in one spin
component squares to the linear factor of the word after deleting idle
letters along the trajectory. On a nonresonant orbit choose a base site.
All unrestricted words from it to any given site have the same linear
factor, since their quotients fix the base site. Choose a square root
of this factor at each site. Rephasing input and output by these roots
should leave only signs. After a known erasure and conditioning on
the erased binary symbol, fixed parity fixes the parity of both surviving
symbol counts. Collective signs then give just one scalar on the branch.
At resonant sites test the remaining tenth roots of unity.

For arbitrary collective permutations and arbitrary collective site
phases in $U(1)$, the exact dimension for $N=2t\ge4$ is
$\binom{2t-1}{t}$. The scalar Gram equations hold on each survivor
weight, even across different lost bits. Balanced complement pairs
attain the bound. Ordering the two surviving labels by their counts
$t-1,t$ gives a coherent decoder for all logical matrix entries.
[Collective phase theorem](walls-collective-phase.md) ·
[Independent review](referee-report-entropy-phase.md)

For actual spin lifts, compute the relative phases realized by the
common words that return both sites in order, then test the
permutations and phases available jointly for a swapped pair. A
finite subgroup separates weight residues. In each phase group,
check which complement pairs in a fixed residue keep both labels
present after every loss, then compare the occupied residue bound
with the dimension of the resulting code.

## 18. Can a moving binary alphabet retain the full erasure dimension?

**Settled for even $N\ge4$.** On the grid and either Penrose side, an
injective assignment of ordered pairs with bounded common edge words
exists from $R$ onward. The maximum dimension after one known erasure
and a collective unknown disk word is $2^{N-2}-1$ at every vertex.
A single choice of amplitudes attains it throughout. Compared with
free placement this costs one dimension precisely for $R\le r<S$.
[Joint threshold](../walls.md#27-moving-a-binary-alphabet) ·
[Independent review](referee-report-walls-block.md)

For a pair of distinct sites with equal stabilizers, the number of
ordered images within $M$ letters is at most linear in $M$. This rules
out a grid of such pairs. At $R$ their orbit is finite by the
[midpoint bound](../../TDCSG/Walls/BlockMidpoint.lean).

**Open.** Can two distinct sites with equal stabilizers have an infinite ordered
orbit for $R<r<S$? A candidate in the disk union must have separation
at most $2\sqrt{r^2-R^2}$. At $r\ge S$ the directed separation theorem
of Section 24 rules out such pairs in the union.

**Three sites.** Three distinct sites with the same stabilizer have
finite ordered orbit for any common radius and common order $n\ge2$.
Replay of moving turns forces opposite cuts when two equally oriented
configurations have nearby offsets. Three distinct sites cannot admit
arbitrarily short opposite cuts.
[Triple theorem](../walls.md#29-three-sites-with-equal-stabilizers) ·
[Independent review](referee-report-walls-triple.md)

## 19. How much information can infinitely many site labels carry?

For a countably infinite logical basis and $N\ge1$ registers, the
sharp worst entanglement fidelity after one known erasure is $1-1/N$
in the isometric decoder model, with a worst case over finite references
in the logical basis. The uniform single-excitation code attains it at
all positions. In particular perfect correction for all known single
losses cannot support such an infinite code. The upper-bound argument
uses the identity disk word.
[Sharp erasure result](../walls.md#31-sharp-fidelity-for-one-known-erasure-in-infinite-dimension) ·
[Independent review](referee-report-walls-infinite-erasure.md)

The marginal trace-distance question uses a different metric. Suppose
each register's reduced state is within trace distance $\varepsilon$ of a
fixed state, with trace distance defined as half the trace norm. Choose a
finite label set capturing all but $\eta$ of the fixed state in each
register. The union bound gives mass at least $1-N(\varepsilon+\eta)$ in
their product. For $\varepsilon<1/N$ and sufficiently small $\eta$, Bessel's
inequality then excludes an infinite orthonormal family. In the uniform
single-excitation construction each marginal is a mixture of the vacuum
and the input, with input weight $1/N$.

**Conjecture for known losses of several registers.** Let $\mathcal E$
be a nonempty family of erased subsets of the $N$ positions. For weights
$w_E\ge0$ summing to one on $\mathcal E$, conjecture that the corresponding
weighted sum of worst fidelities is at most

$$
1-\min_i \sum_{E\ni i} w_E.
$$

In the convex hull proof, weight the environment for pattern $E$ by
$\sqrt{w_E}$ and truncate the erased tuples to a finite set for each
pattern. Outside a common finite box, some coordinate $i$ escapes the
truncations for every pattern containing it. This would give the
proposed weighted bound. If the excitation is placed with probabilities
$q_i$, its survival probability for pattern $E$ is $1-\sum_{i\in E}q_i$.
Finite minimax duality suggests an optimal worst fidelity of
$1-\min_q\max_{E\in\mathcal E}\sum_{i\in E}q_i$, equal to $1-t/N$ when all
losses of $t$ positions are allowed. The weighted bound and extension to
several erased registers remain unproved here. Extra unknown disk words
raise a further question about the decoder.
[Several-loss direction](walls-infinite-erasure.md#open-direction-involving-several-erased-positions)

## 20. Can one decoder return a classical residual and a quantum state?

**Settled for the nonconstant complement code.** Fix the known erased
position and use a synchronized paired plane encoding for the binary
alphabet. One Borel readout returns the displacement from the selected
Penrose vertex and the erased bit on each surviving basis tuple. An
unknown collective disk word on the survivors may depend on the erased
bit. A single syndrome trace recovers every logical matrix unit on each
residual event, also for finite classical mixtures. Bounded Penrose-edge
transport is available exactly at and above $R$. The four-register example
recovers all nine qutrit matrix units.
[Joint recovery](../walls.md#28-joint-recovery-of-the-residual-and-logical-state) ·
[Decoder guide](walls-hybrid.md) ·
[Independent review](referee-report-walls-hybrid.md)

The pair decoder handles independent unknown disk words on the two
syndrome sites and reversal of their order. The logical theorem uses a
collective word on the registers. Exact labels and membership in the
Borel fold image enter the readout. The address is ambiguous under a
common error word, and the trace discards terms between distinct
residuals and, at a shared residual, between different syndromes.
