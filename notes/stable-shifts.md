# Stable frame shifts and fixed coset covers

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Fix a nonzero matching order $n$, a seed $p$, and a radius $r$. Write
$q=\exp(-2\pi i/n)$ and $K=\mathbb Q(q)$. A frame shift at $p$ is a
displacement witnessed by two reachable affine frames of the same linear
factor. If their translation parts differ by $\alpha d$, where $\alpha$
is that factor, the shift is $d$. Every frame shift belongs to $K$ and
is integral over $\mathbb Z$.
[Lean frame shifts](../TDCSG/CriticalRadius/FrameTile.lean) ·
[Integrality](../TDCSG/CriticalRadius/FrameTileConverse.lean) ·
[Rotation field](../TDCSG/CriticalRadius/OrbitSphere.lean)

## Stabilization and realization

The stable space at the seed is
$$
W(r,p)=\bigcap_{\varepsilon>0}
  \operatorname{span}_{\mathbb Q}
    \{d : d\text{ is a frame shift at }(r,p),\ \|d\|<\varepsilon\}.
$$
This is a subspace of $K$. The spaces inside the intersection are nested.
Their dimensions have a minimum, and two comparable subspaces of the
same finite dimension are equal. Consequently some cutoff $\delta>0$
satisfies
$$
W(r,p)=\operatorname{span}_{\mathbb Q}
  \{d : d\text{ is a frame shift at }(r,p),\ \|d\|<\delta\}.
$$
In particular every individual shift shorter than $\delta$ belongs to
$W(r,p)$.

Increasing the radius enlarges $W(r,p)$. At fixed $p$ there is some $t>r$
such that $W(s,p)$ is constant for $r<s\le t$. Among those spaces at all
radii greater than $r$, choose one of least dimension and use monotonicity
below its radius. Write $W_+(r,p)=\bigcap_{s>r} W(s,p)$ for this
common value. The theorem gives $W(r,p)\subseteq W_+(r,p)$ and
allows a jump at $r$.

Stable shifts also transport between seeds. Suppose a frame of factor
$\alpha$ takes $p$ within $s-r$ of a seed $y$ at radius $s$. A shift
$v\in W(r,y)$ then gives $v/\alpha\in W(s,p)$ by prepending the
reachable frame to each short shift used to span $v$. This applies
in particular when $y$ is in the orbit closure at $r<s$. One frame
factor suffices for the whole space $W(r,y)$.

For any $s>r$ and any three vectors $v,w,d\in W(r,p)$ there is one
positive integer $m$ such that every element $x$ of
$\mathbb Z(mv)+\mathbb Z(mw)+\mathbb Z(md)$ with
$\|x\|\le(s-r)/4$ is a frame shift at $(s,p)$. Choose a short-shift
basis for $W(r,p)$ with total norm at most $(s-r)/4$ and clear the
denominators of all three vectors in that basis. A bounded rounding path
for the resulting integer combination implements the displacement while
keeping the offsets within the radius slack. The short-shift basis and
the clearing integer can depend on $s$.
[Lean stabilization and realization](../TDCSG/CriticalRadius/StableShifts.lean) ·
[Bounded rounding paths](../TDCSG/CriticalRadius/FrameChord.lean)

## Coset rays with a fixed subgroup

A normalized switch ray at $(s,p)$ starts at a physical centre
$c_0\in\{-1,1\}$, with both its pulled-back centre and its physical
centre equal to $c_0$. Its states $(a_i,c_i)$ are distinct and
$\|p-a_i\|\le s$. A step satisfies
$q^{k_i}(a_{i+1}-a_i)=c_{i+1}-c_i$ for some $k_i\ge0$. A finite coset
cover by an additive subgroup $H$ means that one finite set $A$
satisfies $a_i\in A+H$ for every $i$.

A normalized ray with a finite $H$-cover at radius $r$ gives arbitrarily
short nonzero shifts in $H$ at $(r,p)$. Cover the bounded positions by
small balls, then find two vertices in one ball with the same coset
representative and the same physical centre. Their difference is in $H$,
and the two normalized frames give the shift. Taking a frame tile from
these short shifts gives three vectors in $W(r,p)\cap H$ whose integer
span has arbitrarily short nonzero vectors.

Conversely, suppose three vectors in $W(r,p)\cap H$ have an integer
span with arbitrarily short nonzero vectors. At each $s>r$ with
$\|p-c_0\|\le s$, the realization result supplies arbitrarily short
nonzero shifts at an intermediate radius, still in $H$. A sufficiently
small tile made from these shifts gives a switch ray at $s$. The three
implementing paths give finitely many coset representatives, since the
offsets used to iterate them lie in $H$. One switch connects the
tile's starting centre to any other physical centre active at $s$,
which adds at most one representative. This direction works for any
additive subgroup $H$. In particular a triple whose integer span is
dense satisfies the short-vector hypothesis.

An infinite orbit at $(r,p)$ gives arbitrarily short nonzero shifts.
A small tile yields a subgroup with a proper integer height that works
at the same seed at every $s>r$ from any physical centre active at $s$.
Conversely, rays at a fixed seed for all $s>r$ imply an infinite orbit at
$r$ by stability of finite orbits to the right. The characterization
also records that at least one physical centre is active at $r$.
A proper integer height is a homomorphism
$h:H\to\mathbb Z$ for which joint bounds on $\|x\|$ and $|h(x)|$ leave
finitely many elements $x$ of $H$.
[Lean fixed-cover construction](../TDCSG/CriticalRadius/FixedCosetWalk.lean) ·
[Covered ray from a tile](../TDCSG/CriticalRadius/SupercriticalCosets.lean)

The subgroup is fixed across the radii, and the ray, coset representatives,
and number of cosets may vary. For a prescribed subgroup $H$, the
existence of a covered ray at every $s>r$ is equivalent to finding a
triple in $W_+(r,p)\cap H$ whose integer span has arbitrarily short
nonzero vectors. In the forward direction choose a witness within
the interval of constancy. In the reverse direction start within that
interval at a radius below $s$ and use any physical centre active at
$s$.

## Fixing both the seed and the subgroup

Let $P$ be any property of additive subgroups. Suppose that for each
$s>r$ there is a normalized ray at some seed with a finite cover by
cosets of some $H$ satisfying $P(H)$. Then there are a single seed $p$
with infinite orbit at $r$ and a single subgroup $H$ satisfying $P(H)$
for which a normalized $H$-covered ray exists at every $s>r$. One
physical centre active at $r$ can be used as the starting centre
throughout. The reverse implication follows by taking these same
choices at every radius.

In fact one can choose a radius $t>r$ and a finite set of candidate
seeds that work uniformly over subgroups. For every $H$ supporting
a normalized ray anywhere at $t$, one candidate $p$ has infinite orbit
at $r$ and supports $H$-covered rays at every $s>r$ from every physical
centre active at $s$.

A stronger inclusion of stable spaces gives this finite list. Cover the
closed disk of radius $|r|+2$, which contains every seed with an infinite
orbit at a radius at most $r+1$. Near a point $p$ with finite orbit at
$r$, nearby orbits stay finite under a small increase of radius. At
each remaining point $p$ choose $\delta_p>0$ so that $W(s,p)$ is
constant for $r<s\le r+2\delta_p$. If $\|q-p\|<\delta_p$ and
$t\le r+\delta_p$, transport by the identity frame gives
$$
W(t,q)\subseteq W(r+2\delta_p,p)=W_+(r,p).
$$
Take a finite subcover by these neighbourhoods and choose $t>r$ with
$t\le r+1$ within all their margins. The centres of the chosen
neighbourhoods with infinite orbit at $r$ form the list. The inclusion
transfers a nondiscrete triple in $H$ to one of those seeds. The
fixed-subgroup criterion now gives the desired rays.

This gives a gap above $r$ in the set of infimum radii for ray
existence over all subgroups $H$ that support a ray somewhere.
A subgroup with infimum below $t$ has a ray at $t$ by monotonicity
and therefore has infimum at most $r$. Equivalently, apply the
quantifier exchange with $P(H)$ meaning that $H$ fails to support
rays at a single seed for every $s>r$. The global subgroup gap still
allows a separate finite coset budget at each radius. Critical
membership in the bounded coset threshold requires an actual cover
at $r_c(n)$, or equivalently a uniform coset budget along radii
decreasing to $r_c(n)$.
[Lean finite seed list and uniform choices](../TDCSG/CriticalRadius/UniformCosetWalk.lean) ·
[Bounded coset threshold](coset-threshold.md)

## Dense triples from independent small shifts

Suppose $n\ge3$, the seed has arbitrarily short pairs of nonparallel
frame shifts at $r$, and $4\nmid\varphi(n)$. Then $W(r,p)$ contains a triple
$v,w,d$ with $v,w$ nonparallel and $d=\alpha v+\beta w$ for which
$1,\alpha,\beta$ are rationally independent. Its integer span is dense
and has a proper height, given by the integer coefficient of $d$.

Here is the obstruction if every such coordinate pair is dependent.
For nonparallel integral $v,w\in W(r,p)$, choose an integral shift $d$
as short as desired and transverse to $v$. One member of any sufficiently
short nonparallel pair works. Its second coordinate
$\beta$ is the ratio of the doubled determinants of $(v,d)$ and
$(v,w)$. These determinants are algebraic integers. Multiplying the inverse of
the fixed denominator by a suitable nonzero integer makes it integral,
so that same integer makes the ratio integral. A nonzero ratio of
sufficiently small absolute value must therefore be irrational. From an
integer relation $i\alpha+j\beta=k$, irrationality forces $i\ne0$.
The integral vector $u=iw-jv$ is transverse to $v$, and
$\beta u=id-kv$ belongs to $W(r,p)$.

Write $\tau=\beta$. Repeat with $u,v$ as the basis to get $x$ transverse
to $u$ and an irrational real $b$ with $x,bx\in W(r,p)$. Testing
$\tau u+bx$ in the basis $u,x$ yields a relation expressing $\tau$ as
a rational combination of $1$ and $b$. Thus $\tau x\in W(r,p)$.
Testing $\tau u+x$ in the basis $u,\tau x$ gives a rational relation
among $1,\tau,\tau^{-1}$ and forces $\tau$ to have degree two over
$\mathbb Q$. The ratio $(\tau u)/u$ puts $\tau$ in $K$. The subfield
of $K$ fixed by complex conjugation has index two and contains
$\mathbb Q(\tau)$, which also has degree two. Hence $4$ divides
$[K:\mathbb Q]=\varphi(n)$.

The argument applies at a fixed seed if the independent small shifts
are available at every $s>r$ instead. Choose one such radius with
$W(s,p)=W_+(r,p)$ and take the dense triple there. The constancy argument
then gives a fixed subgroup for all larger radii.
[Lean dense-triple proof](../TDCSG/CriticalRadius/DenseTriple.lean) ·
[Density and proper height](../TDCSG/CriticalRadius/DenseGenerators.lean)

There is also a converse for a specified seed. Any covered ray at
$(s,p)$ with a dense subgroup and a proper height gives independent
arbitrarily short shifts at $(s,p)$. Otherwise a sufficiently short
tile in the subgroup would have collinear sides. The displacement
would be an irrational real multiple of a nonzero side, which a dense
subgroup with a proper integer height cannot contain. This direction
works at any order.

Consequently, for $n\ge3$ and $4\nmid\varphi(n)$, a seed has
independent arbitrarily short shifts at every $s>r$ exactly when
it has infinite orbit at $r$ and one dense subgroup with proper height
supports rays from that seed at every $s>r$ from every physical centre
active at $s$.
[Dense triples and fixed rays](../TDCSG/CriticalRadius/DenseTripleWalk.lean) ·
[Irrational multiples in dense subgroups](../TDCSG/CriticalRadius/DenseHeight.lean)

## Primitive spin returns

Let $p$ have infinite orbit at $r$. If reachable frames with a fixed
primitive $n$th root $\alpha$ as their linear factor send $p$
arbitrarily close to itself, then $W(t,p)=K$ for every $t>r$.
It also suffices to have these near-returns at every radius above $r$.
For a spin return of phase $a$, the frame factor is $a^2$. The
primitivity condition is on $a^2$ as an $n$th root.

An infinite orbit gives a nonzero stable shift $d$. At intermediate
radii the near-returns can be composed to obtain near-returns with
every power of $\alpha$. Transport of stable shifts by a near-return
of factor $\alpha^k$ gives $d/\alpha^k\in W(t,p)$. These powers
span $K$ over $\mathbb Q$, and $dK=K$ since $d\ne0$ is in the field.

Suppose $W_+(r,p)=K$. Every subgroup $H$ supporting a ray at
**any seed and radius** for this order now works at $p$ for all $s>r$.
Indeed, take the stable triple from that ray. All three elements lie
in $K$, so the same triple works at $p$ at any intermediate radius.
The new initial centre can be any centre active at $s$.

For $\varphi(n)>4$, one explicit choice is the integer span of
$2(1-q),2(1-q^{-1}),2(1-q^3)$. It is dense and has a proper integer
height. Its generators depend only on $n$.
Orders admitting a dense coset walk somewhere are exactly
$7,9,11$ and $n\ge13$. The criteria using independent shifts or
primitive returns each impose a condition on the chosen seed.
[Transfer and explicit subgroup](../TDCSG/CriticalRadius/SpinCosetWalk.lean) ·
[Lean primitive return theorem](../TDCSG/Family/SpinShiftSpace.lean) ·
[Spin phases and frame factors](../TDCSG/Family/ApproximateSpinReturn.lean) ·
[Eligible orders](dense-coset-walks.md)

## Testing the full stable space at one seed

Assume this order admits an infinite orbit at some radius. The converse
also holds. If every subgroup supporting a ray somewhere at this order
works at $p$ at every $s>r$, then $W_+(r,p)=K$. It suffices to test
subgroups generated by two vectors.

First, if a ray at $(s,p)$ has a finite cover by cosets of
$\mathbb Zx+\mathbb Zy$, then $x,y\in W(s,p)$. To see this for $x$,
choose a tile with all three shifts in that subgroup and in $W(s,p)$.
Write a nonzero side as $u=ix+jy$ and the displacement as $d=kx+ly$.
If $x$ lies outside the rational space $W(s,p)$, then $j\ne0$ and
$jd-lu=(jk-li)x\in W(s,p)$ forces $jk-li=0$. This contradicts the
infinite order of $d$ modulo the integer span of the sides.

Now take any nonzero $x\in K$. At an order admitting an infinite orbit
the trace $\tau=q+q^{-1}$ is irrational. The subgroup
$\mathbb Zx+\mathbb Z\tau x$ contains arbitrarily short nonzero
vectors by density of $\mathbb Z+\mathbb Z\tau$ in $\mathbb R$.
The left centre has infinite orbit at some radius, and a turn about
itself returns exactly with factor $q$. Thus its stable space is $K$
at sufficiently large radii and this subgroup supports a ray there.
The hypothesis transfers the subgroup to $p$ at every $s>r$,
forcing $x\in W_+(r,p)$ by the two-generator test.
[Lean fixed-seed criterion](../TDCSG/CriticalRadius/UniversalCosetWalk.lean)

## One seed for every admissible subgroup

Suppose the order $n$ admits an infinite orbit at some radius. Call a
subgroup admissible if it supports a normalized coset ray somewhere at
this order. The following conditions are equivalent.

1. Every admissible subgroup supports a ray at every $s>r$. The seed
   and initial centre may depend on both the subgroup and $s$.
2. For each nonzero $x\in K$ and each $s>r$, some seed $q$ with infinite
   orbit at $s$ satisfies $x\in W(s,q)$.
3. A single seed $p$ has infinite orbit at $r$ and $W_+(r,p)=K$.

For the first implication, test the two-generator subgroup attached to
$x$. For the second, use the finite list $S$ and radius $t>r$ from the
[uniform choice of seeds](#fixing-both-the-seed-and-the-subgroup).
Each nonzero $x\in K$ belongs to some $W(t,q)$ and therefore to
$W_+(r,p)$ for some $p\in S$. A rational vector space cannot be
covered by finitely many proper subspaces. Hence one listed seed
satisfies $W_+(r,p)=K$.

Finally, any admissible subgroup contains a nondiscrete triple of
vectors from $K$. At a seed satisfying the third condition, this
triple supplies rays at every $s>r$. The same seed and any one
physical centre active at $r$ work simultaneously for all admissible
subgroups. The conclusion allows the coset count to grow as $s$
decreases to $r$.
[Lean universal seed theorem](../TDCSG/CriticalRadius/UniversalCosetSeeds.lean)

## Dense walks above the critical radius

Suppose $R=r_c(n)$ is transcendental and $4\nmid\varphi(n)$. Order
seven meets the degree condition since $\varphi(7)=6$. Dense coset
walks exist at every $s>R$ exactly when some infinite critical seed
has arbitrarily short independent frame shifts at $R$. Equivalently,
no $t>R$ admits a common finite set of algebraic directions and
transverse height differences covering all infinite-range switch
walks up to $t$. The implication from independent shifts to walks
holds without the transcendence assumption. In the other direction
the fixed seed and subgroup give independent shifts at all larger
radii, and the disk-dense walk criterion gives an infinite seed with
independent shifts at $R$. These two seeds may differ.

At any order, consider each seed with infinite orbit at $R$ and the
endpoints of its reachable frames with linear factor $1$. If these
translation endpoints lie in finitely many parallel lines for each
seed, dense coset walks at every larger radius force $R$ to be
algebraic. The direction and number of lines may vary with the seed.
Indeed, the translation endpoints include $p+c_i-a_i$ along every
normalized switch walk. Since $c_i$ takes just two values, a finite
set of transverse heights for those endpoints also gives finitely many
heights for the pulled-back centres $a_i$.
[Lean critical alternatives](../TDCSG/CriticalRadius/DenseCriticalAlternative.lean) ·
[Disk-dense walk criterion](../TDCSG/CriticalRadius/SwitchDiskReduction.lean)
