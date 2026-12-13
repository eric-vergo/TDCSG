# Visible terminal circles at optimal switch cost

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Take a weight-zero label $a\in\mathbb Z^5$ and write
$P(a)=\sum_j a_j\zeta^j$. The centre $-1+2P(a)$ can be the final pulled
left centre of a word with exactly $\sum_j|a_j|$ switches. The same word
works for every $r>0$. At some point on that circle the entire prefix is
active and the completed word is discontinuous. These are the
[visible terminal test theorems](../../TDCSG/Walls/Visible.lean).

## Realization and lower bound

For $a\ne0$ choose a [supporting normal](walls-normal.md). Sort the positive
directions and the negated negative directions separately by increasing
score, repeating each according to its multiplicity. The
[paired-run construction](../../TDCSG/Walls/PathExpose.lean) puts every
earlier test strictly below the terminal test. Its first positive direction
scores below the total, and its final negated negative direction scores above
zero. The outward point on the last circle therefore gives the required jump.
For $a=0$ take the empty prefix and append the single left test.

The prefix uses nonempty forward runs of length at most five in left-right
pairs. Each pair costs two switches once the final left test is appended.
Even allowing arbitrarily long forward runs, a pair contributes a difference
of two unit labels, hence at most two to the sum of absolute values. Since
$P$ is injective on the weight-zero layer, any paired-run realization of the
same centre must reach the same label. This proves optimality in this class.

## Consequences at every scale

For $F_{k+2}\le m<F_{k+3}$ the closest noninitial visible centres with at
most $m$ pairs come exactly from the signed golden roots of level $k$, by
the [switch minimum theorem](../../TDCSG/Walls/SwitchMinimum.lean).
Their distance from $-1$ is $2|1-\zeta|(\varphi-1)^k$.

Write a terminal centre as $-1+2(\varphi-1)^k z$. The set of observations $z$
witnessed by jumps agrees with the complete paired-run pattern for every
$k,m$ and $r>0$. Thus for $m=\lfloor pF_{k+2}/q\rfloor$ with $p\ge0$ and
$q>0$ integers, the [pattern stabilization theorem](../../TDCSG/Walls/PathPattern.lean)
applies directly. In each fixed closed observation disk about zero, the visible
pattern eventually equals the rational switch limit exactly, with a single
threshold valid for all positive radii.
