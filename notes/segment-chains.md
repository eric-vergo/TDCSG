# Orbit closures from above and chains at a fixed radius

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol

Written proof outside Lean.

Fix a matching order $n>0$. Write $O_s(x)$ for the orbit of $x$ at
radius $s$ and $X_s$ for the set of seeds with infinite orbit. At any
radius $R$, including $R=r_c(n)$, put
$$
 D_R(x)=\bigcap_{s>R}\overline{O_s(x)}\qquad (x\in X_R).
$$

An **active turn** at $z$ is a rotation through $2\pi/n$ or $-2\pi/n$
about a center $c\in\{-1,1\}$ with $|z-c|\le R$. Its inverse is active
at its endpoint. An **$\varepsilon$-chain** is a finite sequence in
$X_R$ in which each step is an active turn or a jump of length strictly
less than $\varepsilon$. Let $C_\varepsilon(x)$ be the points reachable
from $x$ by such chains. A subset of $X_R$ is **invariant** if it is
closed under all active turns, and **relatively clopen** if both it and
its complement in $X_R$ are relatively open.

**Theorem.** Suppose every $z\in X_R$ admits pairs of real-linearly
independent [frame shifts](../TDCSG/CriticalRadius/FrameTile.lean) at $R$
with arbitrarily small sum of norms. For $x,y\in X_R$ the following
conditions are equivalent.

1. For every $s>R$, $y\in\overline{O_s(x)}$.
2. For every $\varepsilon>0$, $y\in C_\varepsilon(x)$.
3. No relatively clopen invariant subset of $X_R$ contains exactly one
   of $x,y$.

## Approximating turns as the radius decreases

[Orbit monotonicity](../TDCSG/Monotonicity.lean) gives $X_R\subseteq X_s$
for $s>R$. Every point of $O_s(x)$ has the [same orbit](../TDCSG/CriticalRadius/StrictOrbit.lean)
as $x$, so the whole orbit lies in $X_s$. The set of pairs $(s,z)$
with $z\in X_s$ is
[closed in radius and seed](../TDCSG/CriticalRadius/SegmentAttainment.lean).
Indeed a finite orbit gives a [uniform finite bound](../TDCSG/CriticalRadius/Attainment.lean)
nearby, even for a small increase of radius. Hence
$\overline{O_s(x)}\subseteq X_s$ and $D_R(x)\subseteq X_R$.
Each $X_s$ is compact since points outside the two closed disks are fixed.
For $R\le s\le R+1$ all these sets lie in a common compact ball.

Fix $\varepsilon>0$. For all $s>R$ sufficiently close to $R$, each
active turn at radius $s$ starting in $X_s$ can be approximated by a
turn with the same center and sign at radius $R$ in $X_R$, with both
endpoints within $\varepsilon/3$ of their counterparts. Otherwise take a
sequence of offending turns with $s\downarrow R$. Pass to a subsequence
with fixed center and sign and convergent starting points. The limit
belongs to $X_R$ and satisfies the closed disk test. Rotation about the
fixed center is continuous, so the limiting turn approximates both
endpoints and its endpoint belongs to $X_R$. This contradicts the choice
of the turns.

For such an $s$, take any $y\in X_R\cap\overline{O_s(x)}$. Follow a
word from $x$ to within $\varepsilon/3$ of $y$, dropping letters acting
outside their disks since they fix the current point. Replace each
remaining turn independently by an approximating turn in $X_R$. Adjacent
replacements have a gap of less than $2\varepsilon/3$. The initial and
final gaps to $x,y$ are also less than $\varepsilon$, so jumps give the
chain. If no turn remains, one jump suffices. This proves
$$
 X_R\cap\overline{O_s(x)}\subseteq C_\varepsilon(x)
$$
uniformly in $x$, without any bound on word length or any assumption on
frame shifts. In particular, condition 1 implies condition 2.

## Following chains at a larger radius

Fix $s>R$ and write $F=\overline{O_s(x)}$. If $z\in F$ and a word is
[valid](../TDCSG/CriticalRadius/Basic.lean) at $z$ at some radius $t<s$,
then its endpoint at $z$ belongs to $F$. To see this, take points
$a\in O_s(x)$ tending to $z$. The word is valid at $a$ at radius $s$
once $|a-z|<s-t$, by [validity under perturbation](../TDCSG/Family/RepeatWord.lean).
Its global action is an isometry, so these orbit endpoints converge to
the desired endpoint. In particular $F$ is closed under active turns
at $R$.

Now let $z\in X_R\cap F$ and $R<t<s$. Apply the
[local tube theorem](../TDCSG/Family/SegmentTube.lean),
`HasSmallFrameBasis.ball_subset_closure_frameEndpoints`, with seed $z$.
The empty word gives the required initial translation endpoint. Thus
$B(z,t-R)$ lies in the closure of the translation endpoints from $z$ at
$t$. Every such endpoint lies in $F$ by the preceding argument. Taking
the union over $t$ gives $B(z,s-R)\subseteq F$. The words taking $x$ to
the approximating points $a$ may have any rotation factor.

Starting at $x$, we may therefore follow every $(s-R)$-chain inside $F$,
which proves
$$
 C_{s-R}(x)\subseteq X_R\cap\overline{O_s(x)}.
$$
This proves that condition 2 implies condition 1.

## Invariant pieces

For fixed $\varepsilon>0$ the chain relation is an equivalence relation
by reversibility and concatenation. Each class is invariant and relatively
open because it contains all points of $X_R$ within $\varepsilon$ of each
of its members. Its complement is a union of other open classes. Thus a
failure of condition 2 supplies a relatively clopen invariant separator.
Conversely, a separator and its complement are disjoint nonempty compact
sets, hence have positive distance. Active turns cannot cross between
them by invariance and reversibility. Jumps shorter than their distance
cannot cross either. This proves the equivalence of conditions 2 and 3.

**Corollary.** If $X_R$ contains no nondegenerate straight segment, the
[independent shifts theorem](../TDCSG/Family/SegmentCubes.lean),
`hasSmallFrameBasis_of_no_infinite_orbit_segment`, supplies the hypothesis.
Then
$$
 D_R(x)=\bigcap_{\varepsilon>0}C_\varepsilon(x)
       =\bigcap\{A\subseteq X_R\mid x\in A,\ A\text{ relatively clopen and invariant}\}.
$$
These compact classes partition $X_R$. Each is saturated under the
radius-$R$ action, so it contains the full orbit of each of its members.
It also contains the whole connected component in $X_R$ of each member,
since no relatively clopen set can split a connected set.
