# Strip persistence and critical-radius algebraicity

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

A normalized switch walk gives an algebraicity criterion for the matching two-disk critical
radius when its pulled-back centers lie in finitely many cosets of a dense additive subgroup
with a proper integer height. The criterion applies to any order for which such a walk can
be exhibited at the critical radius.

## The coset walk

For $n>0$, write $q=\exp(-2\pi i/n)$ and $r=r_c(n)$. A phase $p$, pulled-back centers
$a_i$, and physical disk centers $c_i\in\{-1,1\}$ satisfy
```math
|p-a_i| \le r,\qquad q^{k_i}(a_{i+1}-a_i)=c_{i+1}-c_i
```
for some integer $k_i\ge 0$ at each step. In the normalized coordinates $v_i=(p-a_i)/2$,
the two conditions say $|v_i|\le r/2$ and $q^{k_i}(v_{i+1}-v_i)=(c_i-c_{i+1})/2$.
[Normalized walk](coordinate-barriers.md#normalized-walk)

Suppose the walk visits infinitely many distinct $a_i$ and every $a_i$ can be written $b_i+z_i$
with $b_i$ in a finite set of algebraic representatives and $z_i$ in a dense additive subgroup
$H$ of algebraic complex numbers. Let $h:H\to\mathbb Z$ be additive. Assume only finitely many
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

## Persistence below a transcendental radius

The strip argument uses a graph with algebraic centers, integer heights, a positive uniform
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

If $r$ is transcendental, all centers at distance exactly $r$ from a phase $x$ fit in an
open disk of radius $r$. Indeed, they lie on a common circle and their pairwise distances
are algebraic. Failure to fit in an open disk of radius $r$ forces $r$ to be algebraic by
the contact criterion. Moving $x$ a little away from a center of such an open disk deactivates
every contact, by the triangle inequality. A source that persists at nearby phases therefore
has a witnessing path at $x$ made entirely of strictly active vertices.
[Contact criterion](../TDCSG/CriticalRadius/AlgebraicContacts.lean)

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

In the coset model this would give an infinite matching two-disk orbit below $r_c(n)$,
contradicting the definition of the critical radius. Thus a walk with the stated coset
and height properties forces $r_c(n)$ to be algebraic.
[Lean strip-persistence theorem](../TDCSG/CriticalRadius/Strip.lean)
