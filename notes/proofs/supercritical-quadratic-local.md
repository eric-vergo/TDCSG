# Local density with a quadratic margin above tangency

Eric Vergo and OpenAI GPT-6.3 Astra

Write $k=\min(m,n)$ and $H=r^2-1$. Suppose $m,n\ge7$, $1<r\le2$ and
$H\ge40000/k^2$. Every orbit starting in the closed rectangle

$$
Q=\{z:|\operatorname{Re}z|\le H/8,\quad |\operatorname{Im}z|\le\sqrt H/8\}
$$

approximates all of $Q$, including the corners. See the Lean proofs of
[local density](../../TDCSG/Supercritical/QuadraticLocal.lean#L268) and
[infinitude](../../TDCSG/Supercritical/QuadraticLocal.lean#L276).
The constant is sufficient and no optimality is claimed.

## Controlling a path of ten turns

Put $s=\sqrt H$. Both rotation factors $u=e^{-2\pi i/m}$ and $b=e^{-2\pi i/n}$
satisfy $0<|1-u|,|1-b|\le 2\pi/k\le 4s/125$. A turn moves zero by at most
$4s/125$, so the change of norm in either direction is bounded by that amount.

For $z$ and $y$ at equal distance from either center $c=\pm1$,
subtract the squared distances to get

$$
2|\operatorname{Re} y-\operatorname{Re} z|
=\big||y|-|z|\big|\,(|y|+|z|).
$$

When both norms are at most $29s/50$, a turn therefore changes the real
coordinate by at most $19s^2/1000$. This extra factor of $s$ is what allows
a quadratic radius margin. Lean [tracks both bounds](../../TDCSG/Supercritical/QuadraticLocal.lean#L67)
for forward and backward steps.

Fix $p\in Q$. Since $s^2\le3$, we have $|p|^2\le(s^4+s^2)/64\le s^2/16$.
For every $z$ with $|z-p|<s^2/200$ it follows that
$|z|\le13s/50$ and $|\operatorname{Re} z|\le13s^2/100$.
After any number of turns up to ten the bounds thus remain

$$
|z|\le (13/50+10\cdot4/125)s=29s/50,
\qquad |\operatorname{Re} z|\le(13/100+10\cdot19/1000)s^2=8s^2/25.
$$

These bounds imply $|z|^2+2|\operatorname{Re} z|\le H$,
so the point remains in both disks. In particular, every turn used here is legal.

## Four steps and their return maps

For the two unrestricted turns, exchanging their order changes the endpoint by
$w=2(1-u)(1-b)$. Appending $j$ turns about the left center changes the difference
to $u^j w$. Undo one word and apply the other, using at most $2(2+j)\le10$
turns for $0\le j\le3$. The translations $\pm u^j w$ are therefore available
throughout the open disk of radius $s^2/200$ about $p$. Moreover

$$
0<2|w|\le4(4s/125)^2<s^2/200.
$$

By the [four-translation criterion](../../TDCSG/Supercritical/LargeLocal.lean#L324),
any orbit closure containing $p$ contains a neighborhood of $p$.
The [irrational return argument](supercritical-large-local.md#an-irrational-rotation-on-a-segment)
works in coordinates centered at $p$. Thus the intersection of an orbit closure
with $Q$ is both open and closed relative to $Q$. Convexity gives connectedness,
so an orbit from $Q$ approximates all of $Q$ and must be infinite.
