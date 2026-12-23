# Strip persistence and critical-radius algebraicity

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

For matching rotation orders, suppose an infinite-range normalized switch walk at
$r_c(n)$ has a finite coset cover with bounded auxiliary coordinates and a jointly
proper integer height. The squared critical radius satisfies a monic quadratic over
the rotation field $K=\mathbb Q(q)$. For $n>2$, the degree of $r_c(n)$ over $\mathbb Q$
is at most $2[K:\mathbb Q]$. If $r_c(n)^2\in K$, the cover also gives two critical
contacts with a center in $K$. Joint density gives three critical contacts.

Taking zero auxiliary coordinates recovers the finite coset cover with a proper
integer height in the plane. A cover by cosets of different such subgroups gives a
new walk at the same radius covered by finitely many cosets of one of those subgroups.
With at least one auxiliary coordinate and joint density, every translate of a
subgroup with a proper integer height in the plane meets the walk's range in finitely
many distinct points.
[Transverse criterion](#bounded-transverse-offsets) ·
[Degree bounds](#degree-over-the-rotation-field) ·
[Finite intersections](#finite-intersections-with-proper-height-cosets)

## The coset walk

For $n>0$, write $q=\exp(-2\pi i/n)$ and $r=r_c(n)$. A phase $p$, pulled-back centers
$a_i$, and physical disk centers $c_i\in\{-1,1\}$ satisfy
```math
|p-a_i| \le r,\qquad q^{k_i}(a_{i+1}-a_i)=c_{i+1}-c_i
```
for some integer $k_i\ge 0$ at each step. In the normalized coordinates $v_i=(p-a_i)/2$,
the two conditions say $|v_i|\le r/2$ and $q^{k_i}(v_{i+1}-v_i)=(c_i-c_{i+1})/2$.
[Normalized walk](../coordinate-barriers.md#normalized-walk)

At any radius, the existence of such a walk with infinitely many distinct $a_i$ is
equivalent to infinitude of the matching two-disk group. For the forward construction,
choose a seed $p$ in an infinite orbit. A switch state $(a,c)$ gives the physical points
$c+q^k(p-a)$ as $k$ varies. Applying a generator either leaves the physical point fixed
or uses the active state for that disk and increments $k$. There are only finitely many
powers of $q$ and finitely many successor states at each switch. Thus the orbit requires infinitely
many reachable states. One can successively take a step into an infinite reachable set
after deleting the current state. To see that such a step exists, group paths by their
last exit from the current state and use finite branching. This gives distinct states
and hence infinitely many pulled-back centers. Consecutive states with the same disk
label would have the same center, so the labels alternate. Conversely, each switch preserves
the orbit of the evaluation $c_i+p-a_i$, and each evaluation has at most two possible centers.
Attainment gives such a walk at $r_c(n)$ whenever any radius admits an infinite group.
[Lean switch-walk equivalence and attainment](../../TDCSG/CriticalRadius/SwitchWalk.lean)

Suppose the walk visits infinitely many distinct $a_i$ and every $a_i$ can be written $b_i+z_i$
with $b_i$ in a finite set of representatives and $z_i$ in a dense additive subgroup
$H$ of $\mathbb C$. Let $h:H\to\mathbb Z$ be additive. Assume only finitely many
$z\in H$ satisfy both $|h(z)|\le B$ and $|z|\le R$ for any fixed $B$ and $R$.

Build a graph on triples $(b,z,c)$ with center $b+z$, height $h(z)$, and edges given by the
switch equation. For an edge $(b,z,c)\to(b',z',c')$, the offset change is
$z'-z=q^{-k}(c'-c)-(b'-b)$. The right side has finitely many possibilities, so height
increases are bounded. The properness assumption makes the vertices finite when the heights
and centers are both bounded. Since the walk's centers are bounded, its lifted heights must
be unbounded above or below. Use $-h$ if unboundedness is below.

Adding $w\in H$ to the offset preserves edges and shifts centers and heights by $w$ and
$h(w)$. These shifts approximate any complex translation at arbitrarily large positive
heights. First approximate the desired shift by density. A small ball at zero contains
subgroup points outside any given finite set, by density in the open remainder. Properness
then supplies a small correction with arbitrarily large absolute height. Choose the sign
of the correction to make its height positive.

At any phase $x$, evaluate $(b,z,c)$ as $c+x-(b+z)$. Fixing the phase and evaluation leaves
at most one offset for each representative and physical disk center. If both endpoints of
an edge are active at radius $s$, the $k$ turns about their respective physical disk centers
are valid. The edge equation says that these two iterates are equal, so the evaluations
belong to the same orbit at $s$. Thus an unbounded active path gives an infinite orbit.
[Lean coset-walk criterion](../../TDCSG/CriticalRadius/CosetWalk.lean)

## Persistence under phase perturbations

The strip argument uses a graph with complex centers, integer heights, a positive uniform
bound $K$ on upward steps, finitely many active vertices in bounded height intervals, and
translations that approximate every shift at arbitrarily large positive heights. A vertex
is active at phase $x$ and radius $r$ when its center is within distance $r$ of $x$. Suppose an
active path can reach arbitrarily high vertices from one starting vertex.

For each phase $x$ and target height $L\ge K$, consider the **sources**. These are vertices
of height in $[0,K)$ from which an active path stays at nonnegative heights and reaches $L$.
A witness can be truncated at the first vertex reaching $L$, so only finitely many vertices
in a bounded height interval matter. Near any phase, this finite set cannot acquire new
active vertices. Accordingly, the source set can only shrink under a sufficiently small
perturbation of phase, or when the target increases.

There is a source at every phase and target height. Take a translation whose rise is above
the initial vertex and whose shift brings the given phase close to the desired phase upon
subtraction. Take a path that reaches at least $L$ above that rise. Its last entrance at
the translation's rise, followed by the rest of the path, translates back to a source at
the nearby phase. Local containment of source sets makes it a source at the desired phase
as well. Minimizing the size of the source set over phases and targets now gives an open
ball on which the same nonempty set $S$ of sources works for all sufficiently high targets.

The perturbation step uses the contacts of each source $u$ separately. Suppose for every
phase $x$ and source $u$ there are arbitrarily nearby phases where all centers at distance
exactly $r$ from $x$ and reachable from $u$ in the underlying graph have distance greater
than $r$. A source that persists at nearby phases then has a witnessing path at $x$ made
entirely of strictly active vertices. Indeed, take a bounded witness at a perturbed phase
close enough that it can only use vertices active at $x$. Each vertex along the witness is
reachable from $u$, so none can be a contact at $x$.

With zero, one or two distinct reachable contact centers, such a perturbation always
exists. For two centers, move perpendicular to the radius from the first center and
choose the sign of the displacement so that its scalar product with the radius from the
second center is nonnegative. In the squared distances to both centers, the positive
square of the displacement ensures a strict increase, including for an antipodal pair.
The same argument applies to one center and a contact at distance zero.

Take the closed ball of half the radius of the open ball with common source set $S$.
At any phase $x$ in the smaller ball, choose a translation $T$ of rise at least $K$ and
shift $w$ such that $x-w$ lies inside the smaller ball. Every $u\in S$ has a strictly
active path at $x$ reaching the rise of $T$ plus the common target height. At its last
entrance at the rise of $T$, the path reaches a translate of a source in $S$ at the shifted
phase. The prefix to this entrance is a finite path with strict inequalities, so it remains
active below $r$ and for nearby phases. Compactness of the smaller ball and finiteness of
$S$ give a single radius $s<r$ at which one can make such a continuation from every
phase and source. Applying the accumulated translations to each continuation makes the
paths concatenate, raising the height by at least one each time. This gives unbounded
active reach at $s$.

[Lean strip-persistence theorem](../../TDCSG/CriticalRadius/Strip.lean)

## Three critical contacts for a dense subgroup

In the coset model, persistence would give an infinite matching two-disk orbit below
$r_c(n)$, contradicting the definition of the critical radius. So there is a phase with
three distinct contact centers reachable from a common source in the underlying graph.

Each edge changes the center by $0$ or $\pm 2q^{-k}$. Since $q^n=1$, these increments lie in
$2\mathbb Z[q]$. Summing along paths puts the three contacts in a single translate of this
additive group. Translate the first contact to zero. The resulting circle of radius $r_c(n)$
passes through three distinct algebraic points, so the circumcenter formula makes the radius
algebraic. The representatives and subgroup elements in the coset cover may be arbitrary
complex numbers.
[Lean coset-walk and algebraicity theorems](../../TDCSG/CriticalRadius/CosetWalk.lean) ·
[Algebraic circumcenters](../../TDCSG/CriticalRadius/AlgebraicContacts.lean)

The same graph translations, applied to the original walk at any radius,
give nonempty interior for the closure of its pulled-back centres and for
the closure of its physical orbit. Dense coset walks exist at some radius
exactly at matching orders $7,9,11$ and $n\ge13$. Finding one at the exact
critical radius remains open at those orders.
[Dense coset classification and interior proof](dense-coset-walks.md)

## Bounded transverse offsets

Let $n>0$ and let $a_i$ be the pulled-back centers of an infinite-range normalized switch
walk at $r=r_c(n)$. Suppose $H\le\mathbb C$ is an additive subgroup, $h:H\to\mathbb Z$
and $w:H\to\mathbb R^k$ are additive, and a finite set $A\subset\mathbb C$ and a bound $B$
give a representation $a_i=b_i+z_i$ with $b_i\in A$, $z_i\in H$ and $\|w(z_i)\|_\infty\le B$
at every step. Require that the height be jointly proper for $F(z)=(z,w(z))$.
For all bounds $L,R$, only finitely many $z\in H$ satisfy $|h(z)|\le L$, $|z|\le R$
and $\|w(z)\|_\infty\le R$.

At any radius, these cover hypotheses give an injective walk at the same
radius with a finite coset cover by a subgroup whose height is proper in the
plane. The compression may change the phase and walk, and the new subgroup
can be nondense. At the critical radius the hypotheses also force
algebraicity.
[Compression proof](transverse-compression.md) ·
[Lean compression](../../TDCSG/CriticalRadius/TransverseCompression.lean)

To prove algebraicity, translate by $-a_0$ so all walk centers belong to
$D=2\mathbb Z[q]$. Recenter each occupied coset at a walk point so its offsets lie in
$H\cap D$. The real span $W$ of joint shifts in $H\cap D$ below a given cutoff
stabilizes for sufficiently small cutoffs. Rounding coordinates in bases of arbitrarily
small shifts shows that the joint shifts lying in $W$ are dense in $W$. Cover the bounded
lifted offsets by finitely many small balls. Offset differences inside each ball belong
to $W$. The physical projection of $W$ is nonzero because the walk visits infinitely
many distinct points. In coordinates on $W$, the refined cover has jointly dense
offsets and a jointly proper height, with physical projection either the plane or a line.
[Lean reduction to jointly dense covers](../../TDCSG/CriticalRadius/TransverseReduction.lean)

In the plane case the product contact argument gives a circle of radius $r$ through
three distinct points $0,2u,2v$ with $u,v\in\mathbb Z[q]$. In the line case divide by a
nonzero element of $D$ on the projected line, making the line horizontal. Product
persistence then forces a horizontal phase line with no common transverse direction
of movement. The contact equations on that line give the degree and field results
below. With $k=0$ this covers the original proper-height criterion in the plane.
[Lean algebraicity from bounded transverse covers](../../TDCSG/CriticalRadius/BoundedTransverseWalk.lean) ·
[Lean product persistence for horizontal lines](../../TDCSG/CriticalRadius/TransverseLineStrip.lean)

If the original range of $F$ is dense in $\mathbb C\times\mathbb R^k$, the plane
case applies directly and gives three critical contacts.
[Lean three-contact theorem under joint density](../../TDCSG/CriticalRadius/TransverseWalk.lean)

The phase distance is the largest of the physical distance and the absolute differences
in the auxiliary coordinates. Joint properness makes $H$ countable by covering it
with countably many finite sets with bounded height and coordinates. Choose a positive
rescaling factor $t$ with $tB<r$ such that no difference $t(w(z)_j-w(z')_j)$ equals
$2r$ for any $z,z'\in H$ and coordinate $j$. Each ordered pair and coordinate
excludes at most one factor, so only countably many factors are forbidden. The
inequality $tB<r$ allows an open interval of positive factors, since an infinite-range
walk requires $r>0$. The rescaling preserves joint density and properness.

The strip graph has the same edges and heights as the plane graph. Give $(b,z,c)$ center
$(b+z,t w(z))$ and start at phase $(p,0)$, where $p$ is the original phase. The auxiliary
bound makes the entire lifted walk active there. Joint properness gives finiteness for
active vertices in bounded height intervals and hence unbounded height along the walk,
after negating $h$ if necessary. Adding a fixed offset to the vertices gives a translation.
The density and properness argument in the plane works in the joint space and gives
translations approximating every joint shift at arbitrarily large positive heights. The
strip persistence proof applies because closed balls in this finite-dimensional phase
space are compact. A smaller product radius gives a smaller physical radius, and evaluation
at the physical phase gives an infinite orbit by the same finite-fiber and edge arguments.
[Lean strip graph and translations](../../TDCSG/CriticalRadius/CosetWalk.lean) ·
[Lean persistence in proper phase spaces](../../TDCSG/CriticalRadius/Strip.lean)

A product contact has distance $r$ in the physical factor or in an auxiliary
coordinate. In each auxiliary coordinate at most one of the two opposing faces has
contacts at a given phase, since their coordinate values would differ by $2r$. Move
that coordinate slightly away from any contacts on that side. The independent physical
perturbation removes all reachable physical contacts whenever there are at most two
distinct physical centers at distance $r$. If this were possible for every phase and
source, the combined perturbation would remove all reachable product contacts and
persistence would contradict criticality. Thus there are three distinct physical contact centers reachable from a
common source in the underlying graph. Their pairwise differences lie in $2\mathbb Z[q]$
by the switch equations. Translation and the circumcenter formula give the claimed
circle and algebraicity.
[Lean rescaling and contact perturbations](../../TDCSG/CriticalRadius/TransverseContacts.lean)

A circle of the order-seven candidate radius can contain at most two distinct
points of a translate of $2\mathbb Z[q]$. The resulting conditional exclusion
of jointly dense transverse covers assumes equality with $r_c(7)$. That premise is false
by the strict upper bound.
[Lean obstruction for transverse covers](../../TDCSG/CriticalRadius/SevenContacts.lean) ·
[Close-pair proof](../order-seven/seven-close-pair.md)

## Finite intersections with proper-height cosets

For $k>0$, joint density and joint properness also constrain any bounded sequence $a_i$
with the same coset cover and auxiliary bound. Let $D\le\mathbb C$ be any additive
subgroup with an additive height $g:D\to\mathbb Z$ proper in the plane, meaning each set with bounded
$|g|$ and bounded physical norm is finite. For every $x\in\mathbb C$ the range of $a_i$
meets $x+D$ in finitely many distinct points. In particular, an infinite-range sequence
of this kind visits infinitely many distinct cosets of every such $D$. The covering
subgroup is $H$ and the separation statement applies to all such $D$, whether dense or
nondense.
[Lean finite intersections and infinite coset range](../../TDCSG/CriticalRadius/TransverseCosets.lean)

These intersections concern the original sequence. When it is an
infinite-range switch walk, compression produces another walk at the
same radius with a finite planar cover.
[Compression proof](transverse-compression.md)

The proof uses uniformly bounded lifts of integer multiples. For an additive map $f$
into a finite-dimensional real normed space and an integer height $g$, suppose elements
with bounded $f$-image have arbitrarily large absolute height. Then some nonzero integer
$m$ has the property that every multiple $\ell m$ is the height of an element whose
$f$-image lies in one fixed ball. To see this, take the linear subspace of directions whose
entire real lines stay within bounded distance of $f(\ker g)$. The subspace contains
$f(\ker g)$ by rounding scalar multiples to integers, and it is closed by finite
dimensionality. For any element $b$ with nonzero height, choose elements $a$ with bounded
$f(a)$ and arbitrarily large $|g(a)|$. The height-zero elements $g(a)b-g(b)a$ show after
division by $g(a)$ that $f(b)$ belongs to the subspace. Approximate $\ell f(b)$ by a
height-zero image with uniform error and subtract the corresponding kernel element from
$\ell b$. This gives the lifts with $m=g(b)$.
[Lean bounded lifts](../../TDCSG/ForMathlib/BoundedLifts.lean)

Suppose $J=H\cap D$ contains infinitely many points in a fixed joint ball. Joint
properness makes their $|h|$ unbounded. Apply the bounded-lift result to $F$ and $h$
restricted to $J$. For any $z\in H$ with $\|F(z)\|<1$, use a bounded lift $u\in J$ of
$m h(z)$. Then $m z-u$ has height zero and uniformly bounded joint norm, so it ranges
over a finite set. Thus $mF(z)$ belongs to one of finitely many translates of $F(J)$.
By joint density of $F(H)$, the closure of $F(J)$ has finitely many translates covering
a neighborhood of zero. One translate has interior, since a finite union of closed sets
with empty interior has empty interior. The closure of $F(J)$ is therefore an open
subgroup of the connected joint space and equals the entire space.

Now use properness of $g$ in the plane. The same infinite jointly bounded set in $J$
has unbounded $|g|$. Apply bounded lifts to $F$ and $g$ on $J$, with resulting nonzero
integer $m'$. For every $z\in J$ with $|z|<1$, subtract the bounded lift of $m'g(z)$
from $m'z$. This leaves an element of the $g$-kernel in a fixed physical ball, a finite
set by properness in the plane. Its auxiliary coordinates and those of the lifts are
bounded, so $w(z)$ is uniformly bounded for all $z\in J$ with $|z|<1$. For $k>0$ this
contradicts joint density of $F(J)$, which requires points in the physical unit ball
with arbitrarily large auxiliary norm. Thus $H\cap D$ has finite intersection with
each jointly bounded window.

To pass to translates, fix one representative $b\in A$. If $b+H$ and $x+D$ have a
common range point with offset satisfying the auxiliary bound, subtract that point
from every other range point in $x+D$ represented by $b$. These differences lie in
$H\cap D$ and are bounded in both physical and auxiliary coordinates. They form a finite
set, and taking the union over the finitely many representatives proves the result.
[Lean density of a subgroup with an infinite bounded window](../../TDCSG/ForMathlib/BoundedLifts.lean) ·
[Lean separation argument](../../TDCSG/CriticalRadius/TransverseCosets.lean)

## Shifts along a line for a nondense subgroup

Translate the phase and all centers by $-a_0$. The switch increments put the translated
centers in $D=2\mathbb Z[q]$. In a nondense subgroup $H$ of $\mathbb C$, all sufficiently
small elements lie on a single real line if any of them is nonzero. Two nonparallel small
elements would generate a lattice with every point of the plane within their combined
lengths of a lattice point, contradicting the existence of an open ball missing $H$.

Refine the finite coset cover by choosing representatives among the translated centers and
requiring that each center lies close to its representative. Such a finite refinement exists
by boundedness. The resulting offsets are small elements of $H\cap D$, and infinitely many
are needed to cover the infinitely many centers. Take a nonzero offset $w$. These offsets
belong to a subgroup $J$ of $H\cap D$ on the line generated by $w$. The restricted height
on $J$ is proper. Infinitely many elements of $J$ lie in each neighborhood of zero.
To see this, cover the bounded set of offsets by finitely many short intervals and take
differences of offsets in one interval containing infinitely many of them. Small nonzero
elements give density along the line, and properness supplies small corrections with
arbitrarily large heights.
[Lean reduction to line shifts](../../TDCSG/CriticalRadius/SmallShifts.lean)

Divide the graph centers and phase by $w$. Its translations are now horizontal and the
critical radius is rescaled to $r_c(n)/|w|$. If this rescaled radius is transcendental, no
phase has three distinct contacts, since all rescaled centers are algebraic. A pair of
contacts on opposite sides of a phase has squared contact radius $Q(y)$, a quadratic in
the phase height $y$ with algebraic coefficients and positive leading coefficient. The
transcendental radius makes $y$ transcendental, so any two such quadratics agreeing at
$y$ must be identical. Moving $y$ toward the vertex of that quadratic opens the overlap
for every opposing pair. For each phase and finite set of active centers, a nearby phase
on the displaced line strictly activates the centers from that set that are weakly active
at a suitable nearby phase on the old line. If there are no opposing pairs, horizontal
perturbations suffice.
[Lean contact transfer](../../TDCSG/CriticalRadius/LineContacts.lean)

The strip construction on a compact phase interval gives a smaller rescaled radius and
unbounded active reach. Multiplying the phase by $w$ and the radius by $|w|$ gives an
infinite group below $r_c(n)$, a contradiction. Thus the rescaled radius is algebraic.
So is $|w|$, and their product is $r_c(n)$.
[Lean horizontal persistence](../../TDCSG/CriticalRadius/LineStrip.lean) ·
[Lean finite coset cover theorem](../../TDCSG/CriticalRadius/LineWalk.lean)

If $r_c(n)$ is nonalgebraic, the set of infinite-group radii is nonempty, since the
empty-set value is zero. An infinite-range switch walk at $r_c(n)$ therefore exists.
Every such walk visits infinitely many distinct cosets of every subgroup with a
proper integer height.
[Lean nonalgebraicity consequence](../../TDCSG/CriticalRadius/SwitchWalk.lean)

## Covers by different subgroups

Suppose finitely many cosets $b_i+H_i$ cover an infinite-range switch walk at radius $r$.
Take an injective walk in the graph of visited pairs $(a_j,c_j)$ and give each vertex the
label of a coset that covers it. Its displacements, physical disk centers, and coset
labels form a word over a finite alphabet. Choose a minimal set of labels that allows
arbitrarily long contiguous blocks. Removing any one of those labels leaves a set that
can only support bounded-length blocks. Thus within the chosen blocks, every label that
occurs in the limiting word has bounded forward gaps.

Compactness of the space of words produces an infinite word whose every prefix agrees
with one of these blocks. Starting the new walk at zero, each finite prefix is a translate
of a block of the injective walk on the original visited states. The new walk is injective
on state pairs and satisfies the same switch equation.
The translated phase constraints are closed disks, and each finite collection has a common
point. Compactness gives one phase at radius $r$ for the entire walk. Differences between
vertices with the same label still belong to that label's original subgroup.

Fix the label of the new starting vertex. Every vertex is within a bounded number of
steps of a vertex with this label. There are only finitely many displacements over that
many steps, so the new walk lies in finitely many cosets of this one subgroup. This
reduction works for arbitrary additive subgroups. If each covering subgroup has a proper
integer height, the degree bounds and algebraicity criterion apply at the critical radius.
[Lean finite-word compactness](../../TDCSG/ForMathlib/FiniteWord.lean) ·
[Lean reduction and degree bounds](../../TDCSG/CriticalRadius/FamilyCosetCover.lean)

## Degree over the rotation field

Write $K=\mathbb Q(q)$ and assume the bounded transverse cover hypotheses. In the
plane case, the three translated contacts are in $K$. Conjugation preserves $K$, so
their circumcenter is in $K$ and its squared distance to any contact belongs to $K$.
The same argument applies if a phase on the rescaled line has three distinct contacts.

Without a triple contact, the obstruction to transverse motion gives an opposing
pair that prevents movement upward and another that prevents movement downward.
The real coordinates of each pair straddle its phase. Their midpoint
heights $M,N$ bracket the height $y$ of the rescaled line, with $M\le y\le N$.
Set $t=(r_c(n)/|w|)^2$, $u=iy$, $m=iM$ and $m'=iN$. For the first pair $a,b$,
equidistance and the squared contact radius give
$$
(u-m)^2=-A(t-B),\qquad
A=\frac{(\operatorname{Re}a-\operatorname{Re}b)^2}{|a-b|^2},\qquad B=\frac{|a-b|^2}{4}.
$$
The coefficients $A,B$ lie in $K$ and $A\ne 0$. The second pair similarly gives
$(u-m')^2=-C(t-D)$ with $C,D\in K$. Conjugation gives $m,m'\in K$.

If $M=N$, the bracket forces $y=M$ and the first equation gives $t=B\in K$.
If $M\ne N$, subtract the equations to solve for $u=\alpha t+\beta$ with
$\alpha,\beta\in K$. Substituting into the first gives
$$
(\alpha t+\beta-m)^2+A(t-B)=0.
$$
When $\alpha=0$, this is linear with nonzero coefficient $A$, so $t\in K$.
When $\alpha\ne0$, the leading coefficient is $\alpha^2$ and division gives a
monic quadratic. Rescaling by $|w|^2=w\bar w\in K$ gives a monic quadratic for
$r_c(n)^2$ over $K$. Its minimal polynomial has degree at most two.
Substituting $X^2$ for $X$ in the minimal polynomial gives
$[K(r_c(n)):K]\le 4$. In particular $[\mathbb Q(r_c(n)):\mathbb Q]\le 4[K:\mathbb Q]$.
For $n>2$, the generator $q$ has nonzero imaginary part because
$0<2\pi/n<\pi$. Since $\mathbb Q(r_c(n))$ is real, it is a proper subfield of
$K(r_c(n))$. The degree formula then gives $[\mathbb Q(r_c(n)):\mathbb Q]\le 2[K:\mathbb Q]$.
[Lean degree bounds for bounded transverse covers](../../TDCSG/CriticalRadius/LineDegree.lean)

## Two critical contacts with a center in the rotation field

Suppose also that $r_c(n)^2\in K$. The three-contact case yields a circumcenter
in $K$. In the opposing-pair case, the rescaled square $t$ lies in $K$ because
$|w|^2=w\bar w$ belongs to $K$. The same midpoint equations give $iy\in K$ in
either case for the midpoint heights. Equidistance to either opposing pair then
gives the real coordinate in $K$ as well.

In the rescaled line case multiply the center and its contacts by $w$, then translate
one contact to zero. In either case we obtain $p\in K$ and nonzero $a\in\mathbb Z[q]$
with $|p|=|p-2a|=r_c(n)$. The same proof works in any intermediate field
of $\mathbb Q\subseteq\mathbb C$ closed under conjugation and containing
$K$ and $r_c(n)^2$.
[Lean field-valued contact theorem](../../TDCSG/CriticalRadius/LineField.lean)

The order-seven candidate has its square in $K$, and the contact obstruction
rules out this pair of contacts at that radius. Its conditional exclusion of
proper-height coset covers is vacuous because the candidate exceeds $r_c(7)$.
In fact, the theorem for radii above $r_c(7)$ produces a finite coset cover
with a proper integer height at the candidate.
[Candidate-radius contact obstruction](../order-seven/seven-candidate.md#boundary-contacts-at-the-candidate-radius) ·
[Lean consequences at the candidate](../../TDCSG/CriticalRadius/SevenConsequences.lean)
