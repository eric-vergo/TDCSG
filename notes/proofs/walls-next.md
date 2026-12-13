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

## 8. Can a stabilizer move every other point infinitely often?

For $r\ge S$ write $H_q=\{g\in G_r:gq=q\}$ and take distinct $p,q$
in the closed disk union. **Conjecture.** The orbit $H_q p$ is infinite.

The [directed separation theorem](../../TDCSG/Walls/FoldStabilizer.lean)
gives $|H_q p|\ge2$. For $|H_q p|\ge5$ try assuming only that
each conjugated disk turn fixing $q$ fixes $p$. Conjugation preserves
that hypothesis after every common step. If a turn genuinely moves $p$,
it must move $q$. In the exceptional case where $p$ is the centre, the
companion's distance to it stays fixed even if only the companion turns.
Thus the distance estimate and transfer of valid words should still
force $p=q$. Its contrapositive supplies a conjugated turn fixing $q$
and moving $p$ in a five-cycle. Next test whether finitely many points
can form an invariant set for all such conjugates.

## 9. Can superposed codewords evade the point obstruction?

For a code with finite support $F$ choose $q\in F$ with nonzero
projection onto the code. If the conjecture in Section 8 holds, each
condition $gp=t$ for $p\in F\setminus\{q\}$, $t\in F$ excludes at most
one coset of an infinite-index subgroup of $H_q$. Prove or apply the
finite coset covering lemma to obtain a single $g\in H_q$ avoiding all
these conditions. On $F$, the compressed permutation then equals the
rank-one projector onto $q$. Its compression to the code is nonzero
of rank one, contradicting the scalar Knill–Laflamme equation in
dimension at least two.

For arbitrary square-summable superpositions, approximate a finite
orthonormal family by finite supports containing $q$. Estimate the
compression error uniformly over all permutations using preservation
of norm. This would extend the obstruction beyond finite support.
Check each step for the point basis with counting measure before
considering a different Hilbert space.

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

## 12. Does the ergodic action weakly mix?

For $r\ge S$, normalized area is the unique invariant probability on
the disk union, and the action has no spectral gap. To test weak mixing,
start with a finite-dimensional invariant space of square-integrable
functions. On each open patch, take the smallest linear subspace
containing almost all values of the vector of basis functions. Use a
strict word to transport the subspace from a patch of minimal dimension,
then use a countable cover to compare these subspaces almost everywhere.
Check the argument at $r=S$, where eight open seeds have finite strict
orbits. [Proposed argument](walls-measure-transport.md#next-question--weak-mixing)

Separately, bound the shortest word taking $0$ within $\varepsilon$ of
$1/4$ for $r\ge S$. The Fibonacci modes suggest a lower bound proportional
to $1/\varepsilon$ by telescoping the defect of a mode with an odd Fibonacci
number and a wavelength comparable to $\varepsilon$. Compare with
algebraic separation of unrestricted endpoints and seek a matching upper
bound using translations that can be executed locally.
[Wave estimate](walls-golden-modes.md#further-question-on-word-length)

## 13. How much regularity can a one-site encoding have?

The [Borel one-site theorem](walls-plane-fold.md) supplies an orbit label
for each nearest-vertex displacement, with uniform edge words exactly
above $R$. The [two-site encoding](walls-plane-pair.md) has an affine
displacement coordinate and a uniform error bound on its recovery.
Both versions use the same Borel choice at ties. The one-site embedding
has null image by the disjoint translates argument.

Can the area conclusion be proved for every Borel injection into the
disk union that separates distinct residuals into different orbits when
$r\ge S$? On the saturation of the image, choose the first word in an
enumeration taking a point into the image. Decode its residual by the
Borel inverse. Orbit separation makes this Borel function invariant.
Positive area would give a conull saturation by ergodicity, on which the
residual is constant almost everywhere. But each fixed residual occurs
at only countably many original points and each disk orbit is countable.
Check the measurability of the saturation and the passage to a single
almost sure value via a countable base.
[Invariant probability](walls-measure-transport.md)

For the explicit [line construction](walls-transversal.md), formalize
failure of continuity on every open displacement disk. On a circle in
the disk compare the line coordinates at antipodal points. A continuous
difference would change sign on a semicircle and vanish somewhere,
contradicting injectivity. Can one give a similar obstruction for other
orbit labels without assuming their image lies on a line?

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

Distinguish these conditional word errors from allowing arbitrary
collective permutations and arbitrary collective site phases in $U(1)$.
For even block length $N$, use the weight decomposition on each branch
to seek an upper bound of $\max_k\binom{N-1}{k}$ on the logical
dimension. The candidate attaining it pairs balanced binary strings
with their complements, giving $\binom{N}{N/2}/2$ basis vectors.
For phases of even order $d$, try weights congruent to $N/2$ modulo
$d$, excluding constant strings. Check the conditional error equations
and the branch dimension bound separately for each phase group.

## 18. Can a moving binary alphabet retain the full erasure dimension?

Suppose an injective assignment of ordered pairs of distinct sites to
the square quadrant uses bounded words on edges, each word acting on
both sites. At $r=R=\sqrt{3+\varphi}$ no pair can be a block. Indeed
all pairs are translates of the initial one by connectedness. For a
block, equality of first sites forces equality of unordered pairs and
hence of ordered pairs. The first projection would then give a forbidden
injective [one-site grid](walls-portals.md). Thus every such moving
alphabet has a singleton intersection. Conditional on such a grid,
[the binary classification](walls-erasure-bound.md) gives dimension
three on four registers, compared with four for free static placement
at $R<S$. This protects the logical state at a given pair. Recovering
the grid address from an unknown word is a separate issue.

**A route to a linear bound at every radius.** A block has equal
stabilizers. In the orbit of a pair with equal stabilizers each generator
genuinely moves both endpoints or neither. Their displacement takes
only the five values $\zeta^j v$ where $v=q-p\ne0$. For a fixed displacement
$v$ try to exclude two first coordinates separated by a sufficiently small
nonzero $\delta=t v+e$, with $0<t<1/2$ and $|e|<t|v|^2/(4r)$ for $r>0$.
Exchange the points being compared to handle the opposite direction.

Up to a first discrepancy in motion, both pairs follow the same rotations
and idle steps. Rotate the differences accordingly. Relative to the test
centre let $x,x+v$ be the genuinely moving pair. After exchanging endpoints
if needed, the nearer idle endpoint is $x+t v+e$. Convexity gives
$$
 |x+t v|^2\le r^2-t(1-t)|v|^2 .
$$
The stated error bound puts the idle endpoint strictly inside, so it
must be the centre. Its distinct idle partner then gives $|v|>r$,
impossible if $|\delta|<|v|-r$ since the corresponding moving partner
is inside the disk. If there is no discrepancy, a word between the two
pairs preserves the displacement, so its common affine action is a
translation by $\delta$. Repeating the word should give an unbounded
arithmetic progression, impossible in the disk union.

Make the resulting local lower bound on perpendicular projection uniform
within each of the five directions. In a ball of word radius $m$ fix also
the accumulated rotation on the first coordinate. Distinct translations
then differ by a nonzero cyclotomic integer with second embedding of size
$O(m)$, so their physical separation is at least $c/m$ by the algebraic
norm. A finite cover by small patches and packing on the projected lines
would give $O(m)$ points. This would exclude both Penrose and grid transport
by block alphabets even below $S$. The argument beyond the projection at
$R$ is a proposed proof to check.

## 19. How much information can infinitely many site labels carry?

For a finite number $N\ge1$ of registers, exact correction of the loss
of any one register precludes an infinite-dimensional logical subspace
even with infinite alphabets. Here is a direct argument to formalize for
the Hilbert space with orthonormal point basis. It only needs the identity
word. In each register the one-register marginal is the same for every
unit code vector by the erasure equations. Choose a finite coordinate
set $F_i$ capturing more than $1-1/(2N)$ of its diagonal mass. The union
bound gives mass greater than $1/2$ on $F=\prod_i F_i$ for every such
vector. For $K$ orthonormal code vectors, Bessel's inequality at each
basis point of $F$ gives $K/2<|F|$. The bound depends on the code.

For an approximate version first specify the error measure. Suppose
that in each register every marginal is within trace distance
$\varepsilon$ of a fixed state, using half the trace norm. Choosing
the finite sets to miss less than $\eta$ of the fixed states leaves
mass at least $1-N(\varepsilon+\eta)$ in the product. This still excludes
infinite dimension for $\varepsilon<1/N$. At equality, encode a state
orthogonal to a vacuum label as the uniform superposition of a single
excitation carrying that state in each of the $N$ possible positions.
Each marginal is a mixture of vacuum and the input with input weight
$1/N$. Check the corresponding sharp bounds for recovery error with a
reference system and for extra collective disk errors separately.

## 20. Can one decoder return a classical residual and a quantum state?

Use a [paired plane encoding](walls-paired-plane-fold.md) for the
alphabet of the [nonconstant complement code](walls-erasure-code.md).
Fix the known erased position and allow a common disk word on the
survivors, possibly depending on the erased bit. Both labels survive.
A coherent change of basis should split off the logical label and
the syndrome, the two observed sites in odd-then-even multiplicity
order. This order may reverse the original alphabet.

Enumerate pairs of inverse words and both orientations. Take the first
choice carrying the syndrome into the Borel image of the plane encoding.
Existence follows by undoing the actual word and ordering. The first
successful test is Borel by countability. Apply the inverse chart and
take the residual. Check that swap exclusion forces the orientation
and that independent orbit separation makes the residual independent
of which successful test was used. The address can change.

Record the residual classically and trace out the noisy syndrome.
Prove recovery on all logical outer products at each fixed input
point, then extend to classical mixtures. This question assumes exact
site readout with unbounded precision. It asks for no preservation
of superpositions across different residuals.
