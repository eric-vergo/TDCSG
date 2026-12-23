# Directions and word counts for thin split cubes

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol

Written proof outside Lean.

Fix a matching order $n>0$ for which some radius gives an infinite group. Put
$R=r_c(n)$, write $X_r$ for the points with infinite orbit at radius $r$,
and let $\mu_n$ be the $n$th roots of unity. Use the real inner product
$\langle z,w\rangle=\operatorname{Re}(z\overline w)$.

Call a unit direction $e$ **tangent** if for some $c\in\{-1,1\}$,
$z\in X_R$ and $\xi\in\mu_n$,
$$
 |z-c|=R,\qquad \langle z-c,\xi e\rangle=0.
$$

**Theorem.** Each nontangent direction $e$ admits a neighborhood $U$
in the unit circle and constants $C,\delta>0$ with the following property.
Fix $R<r<R+\delta$, $L>0$ and a word bound $M$. Suppose that for every
$\eta>0$ there is a [split cube](../../TDCSG/Family/SplitCube.lean) at $r$
with seed $p$, sides $v,w$, displacement $d$ and at most $M$ words per face,
satisfying
$$
 |v|\ge L,\qquad v/|v|\in U,\qquad 0<|d|<\eta .
$$
Then $M\ge C L/(r-R)$. Only the bound on the words translating by $d$
is needed. The other side $w$ can have arbitrary length.

## Proof

There are $0<\rho<R^2$, $\gamma>0$, $U$ and $0<\delta\le1$ such that
for $R\le r<R+\delta$, $z\in X_r$, $c=\pm1$, $\xi\in\mu_n$ and $u\in U$,
$$
 R^2-\rho<|z-c|^2\le r^2
 \quad\Longrightarrow\quad
 |\langle z-c,\xi u\rangle|\ge\gamma .
$$
Otherwise take counterexamples with $\rho,\gamma,\delta$ and the radius
of $U$ tending to zero. The points $z$ remain bounded. Pass to a
convergent subsequence with $c,\xi$ constant. The limit belongs to $X_R$
by [joint closedness in radius and seed](../../TDCSG/CriticalRadius/SegmentAttainment.lean),
giving the excluded tangency.

The face translated by $d$ contains $[p,p+v]$, so $M\ge1$.
By the [sampling lemma](../../TDCSG/Family/WordCoverLimit.lean), among
$M+1$ equally spaced points on the segment including the endpoints, two
use the same word at separation $h\ge L/M$.
Their midpoint belongs to $X_r$ by the
[base face theorem](../../TDCSG/Family/SplitCubeOrbit.lean).
Every prefix of the global word acts by an affine isometry with linear
part $\xi\in\mu_n$. The midpoint passes every disk test by convexity,
so each prefix image $z$ of it still has infinite orbit at $r$.
At a test with center $c$, the two endpoint images are
$z\pm(h/2)\xi u$, where $u=v/|v|$. Taking the larger squared distance gives
$$
 |z-c|^2+h|\langle z-c,\xi u\rangle|+h^2/4\le r^2.
$$

Consequently the same word is valid at the midpoint at the fixed radius
$$
 s=\sqrt{\max\{R^2-\rho,\ r^2-\gamma L/M-(L/M)^2/4\}} .
$$
This radius is independent of $\eta$ and of the chosen cube. The word
still translates by $d$, so arbitrarily small nonzero translations are
valid at $s$. This forces $s\ge R$ by
[`criticalRadius_le_of_small_translation_words`](../../TDCSG/Family/ThinCubeBound.lean).
Thus
$$
 r^2-R^2\ge\gamma L/M+(L/M)^2/4.
$$
Since $r+R\le2R+1$, we can take $C=\gamma/(2R+1)$.

## Consequences

Suppose $r_j\downarrow R$ from above, $L>0$ is fixed and
$M_j(r_j-R)\to0$. If at each $r_j$ cubes with word bound $M_j$
and $|v|\ge L$ exist for every $\eta>0$ with $0<|d|<\eta$ and
$\left|v/|v|-e\right|\le\varepsilon_j$ and $\varepsilon_j\to0$, then
$e$ must be tangent. The theorem would otherwise give a uniform positive
lower bound on $M_j(r_j-R)$.

For sufficiently large $n$, put $\theta=2\pi/n$. Every tangent direction
is within angular distance $O(\theta^{4/3})$ of $\pm i\mu_n$.
Indeed, a point $z\in X_R$ on the circle about $c$ starts an
[infinite switch walk](../../TDCSG/CriticalRadius/SwitchWalk.lean).
If the walk starts at the other center, prepend the switch with exponent
zero, valid since $z$ is in both disks. The
[folded projection](folded-potentials.md) in physical units starts at
$-c(z-c)$ and has infinite range, since the pulled-back centers have
infinite range and there are only two disk labels.
[Angular localization](angular-localization.md) places its initial
direction within $O(\theta^{4/3})$ of $\mu_n$. Perpendicularity to
$\xi e$ gives the claim. These arcs have total length
$O(n\theta^{4/3})=O(\theta^{1/3})$. In particular, for large orders
with $4\nmid n$, the horizontal direction is outside them since its
distance to $\pm i\mu_n$ is at least $\theta/4$. The constants in the
word bound may depend on the order and direction.
