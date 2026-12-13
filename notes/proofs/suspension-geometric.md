# Two-word rotations from a geometric orbit

Eric Vergo and OpenAI GPT-6.3 Astra

**Theorem.** Let $n>0$, $0\le r<s$, $v\ne0$, and let $0<\varepsilon<1$
be irrational. Assume the orbit of $p$ for $GG_n(r)$ contains
$q_i=p+\varepsilon^i v$ for all integers $i\ge0$. For every $\delta>0$ there
is $D\in\mathbb C$ with $0<|D|<\min(\delta,(s-r)/2)$ and two fixed finite
words whose global actions translate by
$$
\tau D,\qquad (\tau-1)D,\qquad \tau=1/(1+\varepsilon).
$$
Both words have cost strictly below $s$ at **every** point of the closed ball
about $p$ of radius $(s-r)/2$. Thus, on $p+[0,1)D$, choosing the first word
for $t+\tau<1$ and the second otherwise sends $p+tD$ to
$p+\{t+\tau\}D$. The formula includes equality at the cut. Every phase has
an infinite orbit, since a repeat would make a positive multiple of $\tau$
integral and hence $\varepsilon$ rational.

**Proof.** A reachable frame from $p$ to $q_i$ gives a valid word at $r$
whose global motion is $z\mapsto u_i(z-p)+q_i$, where $u_i^n=1$. Choose
one for each $i$. Write $B=\min(\delta,(s-r)/2)$. The pairs
$(u_i,u_{i+1})$ have finitely many possible values. In the tail where all
$|q_i-p|<B/4$, choose distinct $i,j$ with identical pairs.

Reverse the word for $i$ and follow the word for $j$. This is valid from
$q_i$ at $r$, and cancellation of the linear factors makes its global motion
translation by $d=q_j-q_i$. Reverse the word for $j+1$ and follow that for
$i+1$ to obtain translation by $q_{i+1}-q_{j+1}=-\varepsilon d$ from
$q_{j+1}$. The displacement $d$ is nonzero because the powers decrease
strictly. Since $|d|<B/2$, the vector $D=(1+\varepsilon)d$ has length below
$B$ and gives the claimed translations.

The maximum disk distance along a word is 1-Lipschitz in the starting point.
Each of the two chosen starting points is less than $(s-r)/2$ from $p$.
Hence every point of the stated closed ball lies strictly less than $s-r$
from both, proving strict validity of the same two words throughout the ball.
The strict inequality $s>r$ supplies the needed margin. This argument gives
no two-word chart at $r$ itself. It also makes no assertion that the chosen
words are shortest or that an intermediate letter cannot visit the segment.

## The two sharp even orders

Take $r=\operatorname{criticalRadius}(n)$ in each row. The geometric sequences
are the critical orbit witnesses of [order eight](critical-radius-n8.md) and
[order twelve](critical-radius-n12.md).

| $n$ | $r$ | $p$ | $\varepsilon$ | $v$ | $\tau$ |
| --- | --- | --- | --- | --- | --- |
| 8 | $\sqrt{10-5\sqrt2}$ | $p^*_8$ | $\sqrt2-1$ | $4\varepsilon i$ | $1/\sqrt2$ |
| 12 | $\sqrt{40-22\sqrt3}$ | $p^*_{12}$ | $2-\sqrt3$ | $2\varepsilon^2 V$ | $1/(3-\sqrt3)$ |

Here $V=\zeta_{12}^5+\zeta_{12}^6$ is nonzero. These are existence results
at **every** larger radius. The words can depend on the radius and the
requested chart size.

## Sharpness of the strict threshold

**Converse.** In any order, a chart with irrational step and both words strict
on the closed ball of radius $|D|$ about its base requires
$s>\operatorname{criticalRadius}(n)$. Indeed, take the maximum on that ball
of the larger of the two cost functions. This maximum exists by continuity
and compactness and is strictly below $s$. Choose a radius strictly between
the maximum and $s$. Both words still realize the same rotation there, so
the group at this smaller radius has an infinite orbit. The critical radius
is at most the smaller radius.

Consequently in both rows above a strict chart at the stated base and slope
exists **if and only if** the radius is strictly above the critical value.
This does not decide existence at equality under closed disk tests, which
allow contact with a boundary.

## Disjoint copies and permutation labels

For either order let $A$ be the left generator at radius $s$. The base point
lies on the left circle of positive radius $r$, hence $A^j p$ for
$0\le j<n$ are distinct. Take $\delta$ smaller than $s-r$ and half the
least pairwise separation. The rotated closed charts are disjoint and lie
strictly inside the left disk. In particular every intermediate letter of
a power of $A$ or $A^{-1}$ is strict there.

Choose arbitrary permutations $P_0,P_1$ of the labels. From label $j$ and
phase $t$, undo $j$ left turns, apply the selected word $w_b$ in the base
chart with $b=\lfloor t+\tau\rfloor$, then take $P_b(j)$ left turns. The
final phase belongs to the base interval before the last turns, so those
letters are strict as well. This gives the skew product
$(j,t)\mapsto(P_b(j),\{t+\tau\})$ with fixed legal words per label and
branch. The two half-open image intervals are disjoint and exhaust the
base, so the inverse uses the inverse permutation on each image interval.

## Lean scope

In `TDCSG.Suspension.Geometric`, `geometric_rotation` proves existence with the
uniform ball and arbitrarily short nonzero span. The proof chooses the span
shorter than the minimum above. The statement bounds its length by the supplied
$\delta$, which can itself be replaced by that minimum.
`StrictRotation.point_injective`, `cost_lt` and `applyWord_eq` check the chart,
strict tests and action of the actual disk words. In `GeometricExamples`,
`eight_strictRotation` and `twelve_strictRotation` specialize the theorem.
In `GeometricThreshold`,
`StrictRotation.infinite_orbit` proves all-phase infinitude,
`StrictRotation.above_critical` proves the converse and
`eight_strictRotation_iff` and `twelve_strictRotation_iff` give the sharp thresholds.
The permutation construction is a written consequence beyond these modules.
