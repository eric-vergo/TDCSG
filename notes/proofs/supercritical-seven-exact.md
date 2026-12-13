# The exact order-seven threshold

Eric Vergo and OpenAI GPT-6.3 Astra

For two turns of order seven let

$$
N=\sqrt{\sec^2(\pi/7)+16\sin^2(\pi/7)},\qquad a=1.623576155885.
$$

The [endpoint theorem](../../TDCSG/Supercritical/SevenExact.lean)
`seven_properties_iff` covers every positive radius and three choices of
seed domain, the closed union, the open union and the closed overlap.
Density always means density in the closed union.

| Property | Exactly which radii |
| --- | --- |
| Some orbit is infinite | $r\ge F_7=\operatorname{criticalRadius}(7)$ |
| Every orbit is infinite and the domain is nonempty | $r\ge N$ |
| Some orbit is dense | $r\ge N$ |
| Every orbit is dense and the domain is nonempty | $r\ge N$ |

In particular, $F_7\le a<2<N$ and the overlap and union thresholds
both equal $N$. This determines both thresholds algebraically. The
argument gives an upper bound for $F_7$ and leaves its exact value open.

## From a scaled copy to the origin

The [shifted pair](../../TDCSG/Physics/Seven.lean) supplies a nonzero
complex number $C$. Inside the system at $a$, one group element acts on
the scaled right disk exactly like the scaled model turn of radius
$A=1.623576492>a$. Negation supplies the left turn. At the model point
$1+A$ the right turn acts nontrivially. Since every group element fixes
every point outside the physical union, we have
$|C|(1+A)\le 1+a$, hence $|C|<1$.

For any seed $x$, write $O_t(x)$ for its orbit at radius $t$. The
[scaling lemma](../../TDCSG/Supercritical/SevenOrigin.lean)
`zero_of_scaled_model` uses

$$
C O_a(x)\subseteq C O_A(x)\subseteq O_a(Cx).
$$

The first inclusion is radius monotonicity. For the second inclusion,
simulate the active turns in a model path. Inactive turns can be omitted.
The shifted pair also supplies a seed $p$ whose orbit closure contains a
ball. Scaling is a homeomorphism, so the orbit closure of every $C^k p$
has interior. Each such orbit is infinite. The set of seeds of infinite
orbits is closed at fixed radius, hence zero also has infinite orbit.

For each $C^k p$ there are arbitrarily short independent shifts. A shift
is the translation difference of two reachable motions with the same
rotation, expressed in their common input coordinates. Otherwise its
orbit closure would lie in a finite union of straight lines, which meets
a small circle inside the ball in only finitely many points. At each
$t>a$ choose $k$ with $|C^k p|<t-a$. The extra margin then lets the same
paths start from zero. The [frame argument](../../TDCSG/CriticalRadius/FrameBall.lean)
now gives, for every $s>a$ and $|x|<s-a$,

$$
\overline B(0,s-a)\subseteq
\overline{\bigcup_{t<s}O_t(x)}.
$$

## From the central disk to the entire union

The [order-seven cubic identity](../../TDCSG/Supercritical/SevenCoverBounds.lean)
gives $a+43/100<N$. At contact, therefore, every point of
$K=\overline B(0,43/100)$ has a strict orbit closure containing $K$.
It also has an infinite orbit directly by moving the seed from zero
and using the spare radius.

The [sector reduction](../../TDCSG/Supercritical/SevenTriangle.lean) and
[four triangles](../../TDCSG/Supercritical/SevenCover.lean) take every seed
in the closed union at $N$ to $K$. This proves universal infinitude there.
For density, reversing arbitrary paths at a boundary contact would require
extra care. The [central transfer](../../TDCSG/Supercritical/CoreTransfer.lean)
uses a dense set of seeds whose paths avoid the boundary circles. Their
paths to $K$ can be reversed on orbit closures, giving density throughout
the union at $N$. Persistence gives the higher radii as well.

The [polygon obstruction](../../TDCSG/Supercritical/EqualGap.lean)
bounds the overlap threshold below by $N$. Since $N>2$, the union and
overlap thresholds coincide. A dense orbit implies universal infinitude
on the closed union, excluding both density predicates below $N$.
