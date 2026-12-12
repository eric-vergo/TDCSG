# Strip persistence and critical-radius algebraicity

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

For matching rotation orders, an infinite normalized switch walk at the critical radius
forces three distinct points of twice the integral rotation ring to lie on a circle of
that radius if the walk's pulled-back centers lie in finitely many cosets of a dense
additive subgroup with a proper integer height. The three points imply algebraicity
of the critical radius.

## The coset walk

For $n>0$, write $q=\exp(-2\pi i/n)$ and $r=r_c(n)$. A phase $p$, pulled-back centers
$a_i$, and physical disk centers $c_i\in\{-1,1\}$ satisfy
```math
|p-a_i| \le r,\qquad q^{k_i}(a_{i+1}-a_i)=c_{i+1}-c_i
```
for some integer $k_i\ge 0$ at each step. In the normalized coordinates $v_i=(p-a_i)/2$,
the two conditions say $|v_i|\le r/2$ and $q^{k_i}(v_{i+1}-v_i)=(c_i-c_{i+1})/2$.
[Normalized walk](coordinate-barriers.md#normalized-walk)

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
[Lean switch-walk equivalence and attainment](../TDCSG/CriticalRadius/SwitchWalk.lean)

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
[Lean coset-walk criterion](../TDCSG/CriticalRadius/CosetWalk.lean)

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

[Lean strip-persistence theorem](../TDCSG/CriticalRadius/Strip.lean)

## Three critical contacts

In the coset model, persistence would give an infinite matching two-disk orbit below
$r_c(n)$, contradicting the definition of the critical radius. So there is a phase with
three distinct contact centers reachable from a common source in the underlying graph.

Each edge changes the center by $0$ or $\pm 2q^{-k}$. Since $q^n=1$, these increments lie in
$2\mathbb Z[q]$. Summing along paths puts the three contacts in a single translate of this
additive group. Translate the first contact to zero. The resulting circle of radius $r_c(n)$
passes through three distinct algebraic points, so the circumcenter formula makes the radius
algebraic. The representatives and subgroup elements in the coset cover may be arbitrary
complex numbers.
[Lean coset-walk and algebraicity theorems](../TDCSG/CriticalRadius/CosetWalk.lean) ·
[Algebraic circumcenters](../TDCSG/CriticalRadius/AlgebraicContacts.lean)

If $r_c(n)$ is nonalgebraic, the set of infinite-group radii is nonempty, since the
empty-set value is zero. An infinite-range switch walk at $r_c(n)$ therefore exists.
Every such walk visits infinitely many distinct cosets of each dense subgroup with a
proper integer height.
[Lean nonalgebraicity consequence](../TDCSG/CriticalRadius/SwitchWalk.lean)

At order seven, the [candidate-radius contact obstruction](seven-candidate.md#boundary-contacts-at-the-candidate-radius)
excludes such a finite coset cover for every dense subgroup with a proper integer height if
the proposed radius equals $r_c(7)$.
