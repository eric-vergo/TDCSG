# Critical widths and covered interval walks

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Let $S$ be a finite set of positive lengths. The interval walk at width $w$
joins two points of $[0,w]$ when their distance belongs to $S$. If there is an
infinite component at some width, Lean proves that the infimum of such widths
is positive, is in the rational span of $S$, and has an infinite component
containing $0$. In particular, algebraic lengths give an algebraic critical
width. [Lean critical-width theorem](../../TDCSG/CriticalRadius/IntervalWidth.lean)

## Subtracting a shortest length

Let $m=\min S$. Replace $w$ by $w-m$, keep $m$, and replace each other length
$d$ by $d-m$. A reduced step of length $d-m$ from $x$ to $y$ lifts through
$x+d=y+m$, which stays in $[0,w]$. Project the original interval by keeping
points at or below $w-m$ and subtracting $m$ from points above it. For an
original ascending edge from $x$ to $y$, the lower endpoint stays fixed
and $y-m$ is linked to $x$ by a reduced step or equals $x$. If $y$ stays in
the reduced interval, the kept length $m$ links $y-m$ to $y$. Each projection
fiber has at most two points. Thus an infinite component exists before
reduction exactly when one exists after reduction.

Reduction also strictly decreases the size of the component of $0$ whenever
the original component is finite and $m\le w$. The reduced component embeds
in the original. Its largest point $z$ has an original edge to $z+m$, which
lies outside the reduced component by maximality. Lengths greater than $w$
can be dropped. A length equal to $w$ gives just the edge between the two
endpoints, which can also be dropped when testing existence of an infinite
component. [Lean reduction and reachability lemmas](../../TDCSG/CriticalRadius/IntervalWalk.lean)

## The minimal counterexample

Fix a rational subspace $K\subseteq\mathbb R$ containing the lengths. The
proof works with thresholds $w$ having finite components below $w$ and some
infinite component at every width above $w$. For a potential counterexample,
the desired conclusion is that $w\in K$ and the component of $0$ at $w$ is
infinite. Start by discarding lengths greater than $w$. The two-sided
threshold property survives this filtering because a finite length set has
a gap just above $w$.

Write $k=|S|$ and set
$$
\eta(S,w)=\frac{|(k-1)w-\sum_{d\in S}d|}{2k+1}.
$$
This is `widthOffset` in Lean. It satisfies $0\le\eta\le w$ after filtering.
The component of $0$ at the comparison width $w-\eta$ is finite in a
counterexample. If $\eta>0$, this width is below the threshold. If $\eta=0$,
then $(k-1)w=\sum_{d\in S}d$ and the sum is positive, so $k-1\ne0$ and
$w\in K$. Failure of the conclusion then requires the component at $w$ to
be finite.

Among counterexamples choose one minimizing $k$, and then minimizing that
finite component size. Reduction and filtering produce another
counterexample at $w-m$. A successful conclusion there would lift the
infinite component and give $w=(w-m)+m\in K$. Minimality of $k$ forces both
operations to preserve the length count. The sum of the lengths therefore
drops by $(k-1)m$, so $\eta$ stays unchanged. The bound on $\eta$ in the
reduced system gives $m\le w-\eta$, and the reduced comparison width is
$(w-\eta)-m$. Its component of $0$ is strictly smaller, a contradiction.
Taking $K$ to be the rational span proves the claim for the critical width.
The filtered length set is nonempty by the threshold property, so its
positive minimum also bounds the critical width from below.
[Lean minimal-counterexample proof](../../TDCSG/CriticalRadius/IntervalWidth.lean)

## When a disk orbit realizes the walk

In the chart $V(x+iy)$ with nonzero algebraic scale $V$, suppose an infinite
interval walk of width $w$ uses positive algebraic lengths $S$. For each
$d\in S$ with $d<w$, the full range of starting phases for the move by $d$
is $[x_0,x_0+w-d]$. A cover supplies a finite chain joining these endpoints.
Each chain step has distinct endpoints and a finite set of algebraic test
centres. Adding $d$ to any phase satisfying the tests gives a point in the
same disk orbit. Validity of the tests at the chain step's endpoints
implies validity throughout that step by convexity. The chain thus covers
the starting range even if its successive phases are out of order. This
lifts the infinite interval walk to an infinite disk orbit, using symmetry
of orbit membership for decreasing steps. The step of length $w$ is
dispensable by the endpoint-edge result.
[Lean chains](../../TDCSG/CriticalRadius/IntervalChain.lean) ·
[Lean orbit realization](../../TDCSG/CriticalRadius/IntervalOrbit.lean)

A word valid at two distinct endpoints and acting as the same translation
at both gives one chain step. Its global affine map has linear factor $1$
because it translates two distinct points by the same amount. Pulling the
disk centres back through its affine prefixes gives finitely many algebraic
test centres that enforce all of its disk tests. The backward form checks
a word at the translated endpoints and uses symmetry of the orbit relation.
[Lean forward and backward word constructions](../../TDCSG/CriticalRadius/IntervalOrbit.lean)

At a transcendental radius, truncate each required chain to the algebraic
critical width $t\le w$ and gather its finitely many endpoint tests. Every
contact at an endpoint is nonvertical in the chart. A centre directly
above or below a contacted phase would have strictly greater distance at
the other endpoint of that nondegenerate step.

The line-motion theorem finds a common nearby height for all the tests and
reassigns their phases so every test is strict. It preserves every
algebraic offset from $x_0$, including $t-d$. Tests at algebraic offsets
are first moved back to $x_0$ by translating their algebraic centres.
The movable-direction result tightens opposing contacts on a nearby
line, and same-side contacts admit a horizontal displacement. Finiteness
gives one smaller chart radius for the whole family. The chain endpoints
retain the required offsets, and each transported step is valid by
convexity. A transported step with coincident endpoints can be dropped. If the initial physical radius was
$r_c(n)$, the new cover would give an infinite group at a smaller
physical radius. The norm of $V$ is algebraic, so transcendence of the
physical radius would imply transcendence of the chart radius.
[Lean line motion](../../TDCSG/CriticalRadius/LineMotion.lean) ·
[Lean chain persistence](../../TDCSG/CriticalRadius/IntervalChain.lean) ·
[Lean algebraicity criterion](../../TDCSG/CriticalRadius/IntervalOrbit.lean)

## The exact covers at orders five and ten

Let $\varphi=(1+\sqrt5)/2$. Both examples use $y=0$. Their two positive
lengths $a,b$ sum to the width, and $a/(a+b)$ is irrational. Adding $a$
modulo $a+b$ uses steps $a$ and $-b$ inside $[0,a+b)$ and gives infinitely
many points.

| Order | Chart scale | Start $x_0$ | Width | Lengths |
| --- | --- | --- | --- | --- |
| $5$ | `embed Five.pointE` | $-1$ | $2$ | $2\varphi-2,\ 4-2\varphi$ |
| $10$ | `embed Ten.dirU` | $1-2\varphi$ | $4\varphi-2$ | $2\varphi-2,\ 2\varphi$ |

At each order, the first two checked words cover the starting range for
$2\varphi-2$ by two segments meeting at $1-\varphi$. The third word
covers the other starting range in the backward form. The checks use the
known exact radii $\sqrt{3+\varphi}$ and $\sqrt{4-\varphi}$, respectively.
Lean derives algebraicity at both orders through the general cover
criterion. [Lean interval examples](../../TDCSG/CriticalRadius/IntervalExamples.lean)

## Scope of the criterion

The argument needs finite chains covering every starting phase for each
required length. An abstract interval threshold, isolated realizations of
its translations, or a list of partial first-return intervals can leave
gaps in that cover. The verified instances give no such cover at the
unresolved orders. [Order-seven partial realizations](../order-seven/seven-candidate.md) ·
[Finite translation graphs on parallel slices](interval-slices.md)
