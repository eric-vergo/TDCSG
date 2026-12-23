# Bridges between strict components at the critical radius

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Fix a matching order $n$ admitting an infinite group, put $R=r_c(n)$
and let $q=\exp(-2\pi i/n)$. Write $J_n$ for the positive radii with
a finitely isolated seed of infinite orbit. Each member of $J_n$ is
algebraic.
[Attainment](../../TDCSG/CriticalRadius/Attainment.lean) ·
[Isolation radii](isolation-radii.md)

A state is $(z,c)$ with $c\in\{-1,1\}$. The closed switch graph at
radius $s$ has $|z|\le s$ and edges
$$
(z,c)\longleftrightarrow(z+q^{-j}(c-c'),c'),\qquad
c'=-c,\quad 0\le j<n
$$
whenever both states are present. The strict graph at $R$ uses $|z|<R$.
The physical evaluation is $y=c+z$. For an edge with second position
$z'$ we have $c+q^jz=c'+q^jz'$, so turning about $c$ and undoing
the turns about $c'$ connects the evaluations. This works with strict
moves on a strict edge. A strict physical orbit consists of all points
reachable by finite paths of turns in open disks at $R$, equivalently
the union of the physical orbits at smaller radii.
[Switch walks](../../TDCSG/CriticalRadius/SwitchWalk.lean) ·
[Strict orbits](../../TDCSG/CriticalRadius/StrictOrbit.lean)

## Result

Call a two-sided injective walk in the closed graph at $R$ a **bridge**
if its negative and positive tails lie in different components of the
strict graph. A two-sided limit of a ray is obtained by taking the root
arbitrarily far along the ray, with convergence on each finite block
of positions and eventual agreement of the layers and step choices.

**Theorem.** For every injective critical switch ray and every vector
$v\in\mathbb C$, some two-sided limit is a bridge with
$$
|z_0|=R,\qquad \operatorname{Re}(\bar z_0 v)\ge0. \tag{1}
$$
The two tails have infinite strict physical orbits. Either these
orbits are disjoint or the physical evaluation at the root is finitely
isolated and
$$
R\in J_n,\qquad R^2\in\mathbb Q(q),\qquad nR/2
\text{ is an algebraic integer}.
$$
In the latter case there is a nonidentity power $\lambda$ of $q$ with
$$
(1-\lambda)z_0\in 2(1-q)\mathbb Z[q].
$$
At prime $n$ this forces $z_0\in2\mathbb Z[q]$ and $R/2$ integral.

Thus at a critical radius outside $J_n$ both tails give distinct
infinite strict physical orbits in one full orbit, in every prescribed
ray's family of limits. The [directional split theorem in Lean](../../TDCSG/CriticalRadius/StrictSplit.lean)
gives limiting contacts with either a split or a collision of affine
frames in the orbit of a given seed. Here the contact is on a two-sided
limit of the chosen path, with the split witnessed by its two tails
unless the isolation conclusion holds.

### Scope of the Lean results

[The directional bridge theorem](../../TDCSG/CriticalRadius/SwitchBridge.lean)
proves (1) and separation of the two tails in the strict switch graph
for every critical ray. Lean records the position $z$ as $p-b$, where
$p$ is the phase and $b$ the pulled-back centre. Each forward tail of
the bridge is a limit of arbitrarily late shifts. In the closed graph
removing both labels at each boundary centre of the root component
separates the same tails. This set of centres is finite. For
transcendental $R$ it has at most two elements, and Lean proves
[disjointness of the strict physical orbits](../../TDCSG/CriticalRadius/BridgeOrbit.lean)
of sufficiently distant opposite states. For a recurrent ray both
tails have its full [labelled closure](recurrent-rays.md).

The general alternative between disjoint physical orbits and finite
isolation, the arithmetic conclusions above and the compact-family
argument below remain outside Lean. A separate Lean theorem proves
that for $R\notin J_n$ a given critical switch ray has a compact set $E$
of split-contact offsets. For each direction $v$, some
$z\in E$ satisfies $|z+t v|\ge R$ for every $t\ge0$. Each offset is
approached on every tail and its limiting physical evaluation has two
disjoint infinite strict orbits rooted at boundary points in its full
orbit. Lean also proves that the ray has either antipodal split
offsets or three distinct split offsets enclosing zero with strictly
positive barycentric weights.
When the ray visits finitely many parallel lines, the split-contact set
is finite, and an antipodal pair or a set of at most two split offsets
forces $R$ to be algebraic.
[Compact ray split contacts](../../TDCSG/CriticalRadius/RaySplit.lean) ·
[Split triangles](../../TDCSG/CriticalRadius/SplitTriangle.lean)

## Why a maximizing cut works

Every switch component at $s<R$ is finite. Its evaluations lie in one
finite orbit, and an evaluation has at most two preimages. At $R$ an
injective ray exists by the switch walk theorem. In any one component
all positions differ from a fixed position by elements of
$2\mathbb Z[q]$. Its circle of radius $R$ therefore contains only
finitely many positions, by [finite intersection with a sphere](../../TDCSG/CriticalRadius/OrbitSphere.lean)
after a translation. There are only two layers, so an injective walk
visits the boundary at finitely many indices. This applies to both
one-sided and two-sided walks.

Take any injective critical ray $(w_i,c_i)_{i\ge0}$. Delete an initial
segment through its last boundary visit if necessary. All remaining
positions have $|w_i|<R$. Choose $t_j>0$ tending to zero so that
$s_j=R-t_j^2>0$ and the first $j$ states translated by $t_jv$ lie
in the closed graph at $s_j$. This is possible by strictness of each
fixed finite prefix. The translated prefix is connected since its
step displacements have not changed.

Give each index $i$ the sign $\epsilon_j(i)=+1$ if
$(w_i+t_jv,c_i)$ belongs to the component of $(w_0+t_jv,c_0)$ at
$s_j$, and $-1$ otherwise, including when it is outside the disk.
The first $j$ signs are positive. Only finitely many are positive,
by injectivity and subcritical finiteness. Choose $k_j$ maximizing
$$
F_j(k)=\sum_{0\le i<k}\epsilon_j(i)
$$
over $k\ge0$. A maximum exists since $F_j(k)$ tends to $-\infty$.
Also $k_j\ge j$, since $F_j(j)=j$ and $F_j(k)\le k$. For $j\ge1$
the signs at $k_j-1,k_j$ are $+1,-1$ respectively. If the translated
state at $k_j$ were present, the step from its predecessor would put
it in the same component. Hence
$$
|w_{k_j}+t_jv|>R-t_j^2.
$$
With $|w_{k_j}|\le R$ this forces $|w_{k_j}|\to R$. Squaring gives
$$
2\operatorname{Re}(\bar w_{k_j}v)>
-(2R+|v|^2)t_j+t_j^3 .
$$

Recenter at $k_j$ and take a diagonal subsequence converging on each
fixed block, including the signs. This uses compactness of the closed
disk and the finite choices of layers, step indices and signs.
Write $(z_i,d_i)_{i\in\mathbb Z}$ and $\epsilon(i)$ for the limit.
It satisfies (1). It is a closed-graph walk and is still injective.
A repetition would require equal layers and zero total displacement
on a fixed finite segment, so the same repetition would occur on the
original ray.

For every $m\ge1$, comparison of the maximum with the cuts $m$ places
to the left and right gives
$$
\sum_{-m\le i<0}\epsilon(i)\ge0,\qquad
\sum_{0\le i<m}\epsilon(i)\le0. \tag{2}
$$
Here $k_j\ge m$ eventually. Two indices whose limiting states are
connected by **any** strict switch path have equal signs. Indeed, for
large $j$ the original segment between the indices has the limiting
step displacements. Thus the two translated endpoints differ from
their limits by the same vector tending to zero. Translating the
entire fixed strict path by that vector gives a path at $s_j$ for
large $j$, and the two indices have equal signs there.

The limiting walk has only finitely many boundary visits, so the signs
are constant sufficiently far out on either side. By (2) the negative
tail has sign $+1$ and the positive tail sign $-1$. Each tail is strict
and they cannot be joined by a strict path. This proves the bridge
claim without a uniform bound on the numbers of boundary visits.

The [formal cut](../../TDCSG/CriticalRadius/RaySplit.lean) tests activity
and membership of the evaluation in the initial physical orbit. Both
tests hold throughout the translated prefix. A switch between active
states preserves membership in that orbit. The
[window argument](../../TDCSG/CriticalRadius/CutWindow.lean) uses the
counts underlying (2) to find a pair of fixed indices beyond
any prescribed central block where opposite signs recur together.
The [strict path argument](../../TDCSG/CriticalRadius/CutPath.lean)
rules out a connection for each such pair, which suffices because
each tail is connected.

## Passing to physical orbits

Each strict tail evaluates into one infinite strict physical orbit by
the two-preimage bound. These orbits belong to the same full orbit.
Each also meets a boundary circle. At the edge from the strict state
immediately before the first boundary visit to that boundary state,
the common point after turning about the two centres lies on the new
boundary and can be reached strictly from the first tail. Apply the
same argument in reverse at the last boundary visit for the other tail.

Suppose the two strict physical orbits coincide. Take indices $i,k$
on the negative and positive strict tails, respectively, and a strict
physical path between their evaluations. To lift this path, represent
the current point as $c+q^jz$, starting with $(z_i,d_i)$ and $j=0$.
A turn about $c$ increments $j$. To turn about the other centre $c'$,
first switch to $(z+q^{-j}(c-c'),c')$, possible strictly by the turn
test, and then increment $j$. Inverse turns can be replaced by forward
powers. At the end switch to the centre $d_k$ if necessary, possible
strictly since $|z_k|<R$. The resulting state is
$(\lambda z_k,d_k)$ for $\lambda=q^{-j}$. We have $\lambda\ne1$
because no strict switch path connects the two tails.

Let $C$ be the component of the whole bridge in the closed graph.
It contains both $(z_k,d_k)$ and $(\lambda z_k,d_k)$. Rotation
$(z,c)\mapsto(\lambda z,c)$ permutes the allowed step directions
and preserves the disk. It therefore maps $C$ onto itself. In particular
for $h$ the order of $\lambda$, all
$$
(\lambda^\ell z_0,d_0),\qquad 0\le\ell<h,
$$
are reachable boundary states in $C$.

Choose finite paths to these states from the root. Their positive disk
tests isolate the root evaluation. In detail, impose the initial disk
test and the tests at each switch after the turns about the old centre.
For a second seed displaced by $u$, the same successful turns and inverse
turns give a displacement of $u$ again after each switch. Thus the tests
imply $|\lambda^\ell z_0+u|\le R$ for every $\ell$. Summing the squared
inequalities and using $\sum_{\ell<h}\lambda^\ell=0$ gives
$h|u|^2\le0$. The root evaluation has infinite orbit, so $R\in J_n$.
[Prefix tests](../../TDCSG/Family/WordIsolation.lean) ·
[Contact criterion](../../TDCSG/Family/IsolationContacts.lean)

A path between two states on the same layer has even length. The
coefficients of its successive signed doubles of powers of $q$ alternate
in sign. Its total displacement lies in $2(1-q)\mathbb Z[q]$, by
pairing consecutive terms. Apply this to the two boundary states with
positions $z_0$ and $\lambda z_0$. It gives the claimed ideal membership,
so $z_0\in\mathbb Q(q)$ and $R^2=z_0\bar z_0\in\mathbb Q(q)$.
Since $h=\sum_{\ell<h}(1-\lambda^\ell)$ is divisible by $1-\lambda$
in $\mathbb Z[q]$, we have $hz_0/2\in\mathbb Z[q]$. Hence
$(hR/2)^2$ and $hR/2$ are algebraic integers, as is $nR/2$ since
$h$ divides $n$. If $\lambda$ is a primitive $n$th root, then $q$ is
a power of $\lambda$ and $1-\lambda$ divides $1-q$. Cancelling gives
$z_0\in2\mathbb Z[q]$. This applies to every nonidentity power at prime
order. [Related frame arithmetic](../../TDCSG/CriticalRadius/FrameCollision.lean)

## Consequences for a family of walks

Fix a ray, and let $X$ be its set of two-sided limits. This is compact
and shift-invariant in the finite-block topology above. In a converging
sequence of such limits, one can approximate the $j$th limit on the
block from $-j$ to $j$ by a segment rooted at least $j$ places out on
the original ray. Choosing position errors below $1/j$ proves closedness.
The argument below also applies to **any nonempty compact shift-invariant
family of two-sided injective critical walks**. The forward ray of
any member has all its two-sided limits in that family.
[Recurrent tree paths](critical-tree-words.md)

There is a compact set $E$ of root positions of bridges in $X$ with
$0\in\operatorname{conv}E$. To define it, take walks in $X$ with
$|z_0|=R$ and signs satisfying (2) and agreeing whenever the two
states are joined by a strict path. These conditions define a closed
subset of $X\times\{-1,1\}^{\mathbb Z}$. In fact a failure of sign
agreement persists in a neighborhood. Fix the finite strict path
witnessing it, preserve the finite block of walk steps between its
endpoints and translate the path by the common small displacement
of those endpoints. Project onto the root position to obtain $E$.
All the resulting walks are bridges by the tail argument. For each
$v$ the construction gives a point of $E$ satisfying (1). Separation
of a point from a compact convex set now gives the convex hull claim.

If $X$ is minimal under the shift, both tails of each of these bridges
are dense in the position sets of $X$ with the layer recorded.
Indeed each of the forward and backward limit sets of a member is a
nonempty compact invariant subset and therefore all of $X$. This
density refers to the visited states. The two strict components can
extend beyond the position sets.

At most three members of $E$ suffice to put zero in their convex hull,
by planar convexity. If these contacts occur in one closed switch
component, the positive tests along paths to them isolate a seed as
in the rotation argument, now using a weighted sum with barycentre
zero. In particular $R\in J_n$. Outside $J_n$ at least two closed
components are needed to supply such contacts, even in a minimal
family. At transcendental $R$ at least one distance between the chosen
contacts is transcendental. Two antipodes give distance $2R$, and for
three distinct contacts the three side lengths determine $R$ by the
circumradius formula.
[Algebraic distances and radii](../../TDCSG/CriticalRadius/AlgebraicContacts.lean)

The argument does not put the selected contacts in the same component.
Density of both tails of a minimal walk gives approximation, which does
not establish a finite path between exact contacts. Also, a physical
split alone is compatible with algebraicity, as the
[fivefold example](../../TDCSG/CriticalRadius/SplitExamples.lean) shows.
