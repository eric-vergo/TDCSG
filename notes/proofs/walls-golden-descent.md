# Fivefold descent and exact Penrose access

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The disk centres are $-1,1$ and a forward turn rotates its closed disk clockwise
through $2\pi/5$. Paths allow inverses. Let $R=\sqrt{3+\varphi}$ be the first
infinite radius, $S=2\sqrt{4-\sqrt5}$ the necklace radius and $T(x)$ the least
radius at which the closed orbit of $x$ is infinite. Write
$K(r,x)=\bigcap_{s>r}\overline{O_s^{<}(x)}$, where $O_s^{<}$ uses paths at
radii strictly below $s$.

## One decrease suffices

The fivefold finite-cut supremum is exact for every represented pair if and
only if every nonzero $x$ has a point of smaller norm in $K(T(x),x)$. The
equivalent word test asks for a bound $\eta<|x|$ so that every larger strict
orbit has a site of norm at most $\eta$. The equivalent value formula is

$$T(x)=\inf_w\max\{\operatorname{price}_x(w),\ R+|w(x)|\}.$$

At $r\ge T(x)$ the enlarged closure is compact. Each of its points $y$ has
$T(y)\le r$ and shares the strict orbit closure of $x$ at every $s>r$.
Minimizing norm on $K(r,x)$ therefore reduces the approach to zero to one
strict decrease inside the minimizer's own enlarged closure. A common norm
bound on strict endpoints passes to the intersection by compactness. The
formula uses the same approach to zero. A strict path into the ball
$|z|<s-R$ reaches the strict orbit closure of zero at radius $s$. On the
critical chord the formula holds even at seeds with no unrestricted word
to zero. The nondegenerate chord is uncountable, while the unrestricted
endpoints from zero form a countable set. Hence the infimum can be
unattained. [Descent and value](../../TDCSG/Walls/GoldenDescent.lean) ·
[Critical chord example](../../TDCSG/Walls/GoldenDescentGeometry.lean)

## Why a nonzero minimum is impossible

The [geometric reduction](../../TDCSG/Walls/GoldenDescentGeometry.lean)
confines any obstruction to a sector of the radius-two overlap.
The [crossing argument](walls-cut-descent.md) excludes one everywhere.
For each $s>T(x)$ take an intermediate radius $t$. The orbit at $t$
is infinite, comes arbitrarily close to zero, and lies in the strict
orbit at $s$. Thus $0\in K(T(x),x)$. For $T(x)>R$ one can take
$t=T(x)$ itself and use the [attainment theorem](../../scripts/walls/CutDescent.lean)
to obtain a minimizing word in the displayed infimum.

## Exact access to a Penrose crop

For the [forty-site pin](walls-pin-germ.md) $p=y+h$, $|h|\le1/1000$, the
closed contact word reaches $a=\zeta^4h$ at $t=T(p)=|v+h|$. All strict orbit
sites at $t$ have norm at least $99/1000$. The anchor has norm at most
$1/1000$, so contact produces a genuine descent. Its radius margin permits
the zero-seed translations from $a$ at a common radius $s<t$.

For any bounded crop, both prescribed one-sided Penrose tilings, and all
sufficiently late $k$, the placement is $q\mapsto a+2E(\varphi-1)^kq$ with
$E=\zeta-\zeta^2$. All four corners of every crossing tile enter the single
closed orbit of $p$ at $t$. Each corner has endpoint cost exactly $t$ from
$p$. Its norm is less than $99/1000$ at these scales, which excludes access
strictly below $t$. From $a$ the edges already have valid words at $s<t$,
one per directed edge vector at each scale. More generally, each
unrestricted affine motion from $a$ ending within $1/16$ of zero has a
strict realization at $t$, and its endpoint has cost exactly $t$ from $p$.
[Penrose transport and exact costs](../../TDCSG/Walls/GoldenDescentPenrose.lean)

The construction gives prescribed patches in a single interior orbit.
The critical chord seeds also give such placements at every radius above
$R$. Hearn's original seed and registration remain open, as does a rule
for selecting tiles from the full observed orbit.
[Hearn's talk](https://youtu.be/uHyO7eVun08) ·
[Two-Disk Compound Symmetry Groups, p. 36](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=8)

The [criterion for arbitrary seeds](walls-penrose-transport.md)
retains one anchor for all crop sizes. The pin calculation supplies
an explicit entrance and a choice uniform over perturbations.

The downstream script checks that the entire pin neighborhood has threshold
strictly between $R$ and $5/2<S$. It also checks the forty-site count, the
unperturbed exact cost and the core axiom lists.
[Lean checks](../../scripts/walls/GoldenDescent.lean)
