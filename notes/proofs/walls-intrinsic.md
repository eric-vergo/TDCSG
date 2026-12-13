# Which circles can one physical word reveal?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Count a switch whenever adjacent letters test different disks. Forward and
inverse turns about the same centre cost nothing between them, and either
first disk is free. Fix $r>0$. Say that $c$ is observable at budget $2m$ if
one word with at most $2m$ switches acts discontinuously at infinitely many
points of the circle of radius $r$ about $c$.

Write $P(a)=\sum_{j=0}^4 a_j\zeta^j$ for the projection at a primitive fifth
root of unity. The [classification](../../TDCSG/Walls/Intrinsic.lean)
gives exactly the centres
\[
  \pm(-1+2P(a)),\qquad a\in\mathbb Z^5,\quad
  \sum_j a_j=0,\qquad \sum_j |a_j|\le 2m.
\]
The two signs give disjoint sets. The definition only uses a word, its
switch count and its action on the circle.

## From discontinuities to a label

For each word there are finitely many possible histories of active and idle
turns. Off their test circles the action locally agrees with a single
affine motion. Distinct circles of equal radius meet in at most two points.
Thus infinitely many discontinuities on one circle force its centre to be
a test centre of some history of the word.

The [cost bound](../../TDCSG/Walls/IntrinsicCost.lean) follows that history.
At each test pull the disk centre back by the previous active turns. Deciding
whether to keep the current turn leaves its own pulled centre fixed. Moving
to the opposite disk adds $2\zeta^j$ for a left-to-right switch or
$-2\zeta^j$ for a right-to-left switch, since the inverse prefix rotates
differences by a fifth root of unity. Each change therefore adds a signed
basis vector to the label relative to the first centre. Its weight is the
index of the current disk minus the index of the first, with indices zero
on the left and one on the right.

If the two disks agree, the label already has weight zero. Otherwise changing
the reference centre costs one more basis vector in direction zero.
Negating the label when necessary gives the displayed sign convention.
The resulting weight-zero label has even sum of absolute values, so the
bound $2m+1$ improves to $2m$. This rounding explains the even budgets.
For example, a right turn followed by a left test can already reveal a
left centre with label $e_0-e_1$ using one switch.

## Realizing both signs

The [visible terminal construction](walls-visible.md) supplies a prefix and
a last left test with exactly $\sum_j |a_j|$ switches. On a relatively open
arc of the terminal circle all earlier turns stay active and the completed
word is discontinuous. Rotating the contact point about the centre by small
angles gives infinitely many distinct points of that arc. Negating the
plane and exchanging the two disks conjugates the physical actions and
preserves every switch, giving the opposite sign.

If the signs coincided for labels $a,b$, then $d=e_0-a-b$ would have weight
one and projection zero. Both $5d$ and the all-ones vector would have weight
five and projection zero. Injectivity on a fixed weight layer would force
$5d$ to be the all-ones vector, impossible over the integers.
