# Folded potentials for matching disk rotations

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

$$
F(z)+F(\zeta^k-z)=f(\zeta^k)
\qquad\bigl(z,\ \zeta^k-z\in D_{r/2},\ 0\le k<n\bigr).
$$

Here $D_{r/2}=\{z\in\mathbb C:|z|\le r/2\}$ is the folded disk for
physical radius $r$, and $\zeta=\exp(2\pi i/n)$ for matching order $n>0$.
The matching disk group $GG_n(r)$ is finite **if and only if** this
single equation has a bounded real-valued solution $F$ on $D_{r/2}$.
Choose **any fixed** $\mathbb Q$-linear functional $f:\mathbb C\to\mathbb Q$
with $f(1)=1$. For existence, extend $\{1\}$ to a rational basis of
$\mathbb C$ and send the other basis elements to zero. The same $f$ works
across orders, and at each order the equation uses only the finite list
$f(1),f(\zeta),\ldots,f(\zeta^{n-1})$. Rational values on the right are
viewed as real numbers. When the set of infinite-group radii is nonempty,
attainment gives existence of an exact bounded solution precisely for
$r<r_c(n)$.
[Exact equivalence](../TDCSG/CriticalRadius/RationalPotential.lean) ·
[Attainment](../TDCSG/CriticalRadius/Attainment.lean)

## Why the exact equivalence holds

**Finiteness gives a bounded solution.** Additivity gives the unrestricted
solution $g(z)=f(z)$ on $\mathbb C$. Add a sign $s\in\{-1,1\}$ to each folded
vertex and let each edge send $(z,s)$ to $(\zeta^k-z,-s)$. The signed
function $P(z,s)=s\,g(z)$ changes along this edge by a signed copy of
$f(\zeta^k)$. Under $z\mapsto 2z-1$, a folded component maps into the
union of physical orbits of a seed, its negative, and their conjugates.
With the two signs, each component therefore has at most $8|GG_n(r)|$
vertices. Along a path without repeats, each change of $P$ is bounded by
the largest absolute weight. Hence the oscillation of $P$ is uniformly
bounded across components. Subtract the minimum of $P$ in each
component to get a bounded $Q$ with the same edge differences. Since
edges flip signs, $F(z)=(Q(z,1)-Q(z,-1))/2$ satisfies the equation.
The same centering argument works for any weight with an unrestricted
solution.
[Centering proof](../TDCSG/CriticalRadius/CenteredPotential.lean) ·
[Folded orbit correspondence](../TDCSG/CriticalRadius/FoldedWalk.lean)

**A bounded exact solution gives finiteness.** An infinite group gives
a switch walk with infinitely many distinct pulled-back centers $a_i$.
A switch of label $k_i$ has displacement
$a_{i+1}-a_i=(s_{i+1}-s_i)\zeta^{k_i}$, where $s_i=\pm1$ is the physical
center and $s_{i+1}=-s_i$. The folded position for seed $p$ is
$z_i=-s_i(p-a_i)/2$. Thus $z_{i+1}=\zeta^{k_i}-z_i$, and the difference
of $2s_i F(z_i)$ between successive steps is the signed switch weight.
Rotating the solution to $F(\zeta^j z)$ gives the weight
$w\mapsto f(\zeta^j w)$. Telescoping bounds each of the $n$ coordinates
$T_j(a_m-a_0)=f(\zeta^j(a_m-a_0))$ uniformly in $m$. These coordinates
are integer combinations of the finitely many $f(\zeta^k)$, so they
lie in a common lattice $D^{-1}\mathbb Z$ for a positive integer $D$
clearing the denominators. A bounded tuple of these coordinates has
only finitely many possible values. The coordinates separate offsets
in $K=\mathbb Q(\zeta)$, which contains all the switch displacements.
Indeed, if all $f(\zeta^j x)$ vanish for $x\in K$, the root powers span
$K$ over $\mathbb Q$, so $f(bx)=0$ for every $b\in K$. A nonzero $x$
would give $f(1)=0$ by taking $b=x^{-1}$. The tuple therefore determines
$a_m-a_0$, contradicting the infinitely many distinct centers.
[Infinite switch walks](../TDCSG/CriticalRadius/SwitchWalk.lean) ·
[Rational coordinates](../TDCSG/CriticalRadius/RationalPotential.lean)

## The unit weight at prime orders

For prime $n$, one can use the weight $\mathbf 1_{k=0}$ in the folded
equation. To obtain an unrestricted solution, take a real-valued
$\mathbb Q$-linear map $L$ with $L(1)=1$ and $L(\zeta^j)=0$ for
$1\le j\le n-2$. The prime
cyclotomic degree $n-1$ makes $1,\zeta,\ldots,\zeta^{n-2}$ linearly
independent. Set $g(z)=L(z/(1-\zeta))-\tfrac12 L(\zeta/(1-\zeta))$.
Its endpoint sum is $L((\zeta^k-\zeta)/(1-\zeta))$. This is $1$ for
$k=0$, and for $1\le k<n$ the argument is
$-\sum_{j=1}^{k-1}\zeta^j$, giving zero. Centering now gives a bounded
solution whenever the group is finite.
[Prime-order proof](../TDCSG/CriticalRadius/PrimePotential.lean)

At every nonzero order, an exact bounded unit-weight solution implies
finiteness. Its rotations bound the signed integer count for each
root direction, and those counts determine the walk displacement.
The converse can fail at composite orders. At $n=4$ and $r=\sqrt 2$,
the four vertices $(1+i)/2,(-1+i)/2,(-1-i)/2,(1-i)/2$ form a cycle
with rotation factors $i,-1,-i,1$, in that order. The alternating sum of
endpoint sums around the cycle is zero. The alternating sum of unit
weights is $-1$, so the switch equations are inconsistent. The order-four
disk group is finite at all radii. The rational functional in the opening
equation gives the equivalence for composite orders as well.
[Exact unit-weight implication](../TDCSG/CriticalRadius/FoldedPotential.lean) ·
[Orders with infinite-group radii](../TDCSG/CriticalRadius/Nonempty.lean)

## Signed drift and approximate potentials

For a bounded injective switch walk covered by finitely many cosets
of a subgroup with a proper integer height, assign to each vertex
the height of its offset from a chosen coset representative. Properness
means that bounded height and bounded physical norm leave only finitely
many subgroup elements. At each height and coset, comparing all vertices
with one of them gives a uniformly finite set of kernel offsets in the
disk of radius $2r$. There are two possible physical center labels per
offset. Thus the height sequence has uniformly bounded multiplicities.
If the height at step $m$ were $o(m)$, the range of heights through step
$m$ would have width $o(m)$, too few to account for the $m+1$ vertices.
The height extends to a real-valued additive map on $\mathbb C$. The
coset representatives contribute a bounded correction, so the map's
average displacement fails to tend to zero. The supercritical coset
cover supplies such a walk at every $r>r_c(n)$ when an infinite-group
radius exists.
[Height drift](../TDCSG/CriticalRadius/HeightDrift.lean) ·
[Supercritical coset cover](coset-threshold.md)

A signed unit switch counts $+2$ on a rightward switch and $-2$ on a
leftward switch of rotation factor $1$, and zero for other factors.
Rotation reduces the other directions to this one. Every additive
observable of displacement is a linear combination of the signed counts
in the root directions. Consequently at each supercritical radius some
injective walk has a signed unit count per step that fails to tend to
zero. Below $r_c(n)$ there are no injective infinite walks. For an order
admitting an infinite group, $r_c(n)$ is the supremum of radii at which
every injective walk has vanishing average signed unit count.
[Signed switch balance](../TDCSG/CriticalRadius/SignedSwitch.lean)

With edge error at most $\varepsilon$ and $|F|\le B$, the same signed
telescoping argument gives, for a weight $w$,
$$
\left|\sum_{i=0}^{m-1}(s_{i+1}-s_i)w(\zeta^{k_i})\right|
\le 4B+2m\varepsilon.
$$
Arbitrarily small errors for the unit weight force signed switch balance.
For each fixed error the limit superior of the absolute average is at
most $2\varepsilon$, so the bounds on the potentials may depend on the
error. When an infinite-group radius exists, arbitrarily accurate
potentials for every additive observable also imply $r\le r_c(n)$.
Below $r_c(n)$ centering gives exact solutions for all additive
observables, so the supremum of radii admitting those exact solutions
is $r_c(n)$.
[Approximation bounds](../TDCSG/CriticalRadius/FoldedPotential.lean) ·
[Exact supremum](../TDCSG/CriticalRadius/CenteredPotential.lean)

## Order seven

Let $r_*=2R$ be the algebraic candidate. The four-word
certificate gives an infinite group at $r_*$, so $r_c(7)\le r_*$ and
there is no exact bounded unit-weight solution at $r_*$. Equality
$r_c(7)=r_*$ is equivalent to having an exact bounded unit-weight
solution at **every** radius below $r_*$. At $r_*$, either arbitrarily
accurate bounded unit-weight solutions or signed switch balance for every
injective walk would prove equality. Establishing the sharp
lower bound remains open. Algebraicity of $r_c(n)$ in general also
remains open.
[Four-word certificate](seven-upper.md) ·
[Order-seven exact criterion](../TDCSG/CriticalRadius/PrimePotential.lean) ·
[Order-seven approximation criterion](../TDCSG/CriticalRadius/FoldedPotential.lean) ·
[Candidate and bounds](seven-candidate.md#bounds-and-a-test-of-the-boundary-seed)
