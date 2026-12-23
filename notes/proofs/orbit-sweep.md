# Sweeps on two copies of an infinite set

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix $n>0$ and $R(x)=c+u(x-c)$ with $c,u\in\mathbb C$.
**A nonreal multiplier is necessary and sufficient to guarantee an
$n$-link sweep on $S\cup R(S)$ for every infinite $S\subseteq\mathbb C$.**
The quantifier over $S$
matters. When $u$ is real, take the vertical line through $c$. Its image
stays on that line, so no link can have a strictly rightmost endpoint.

A sweep consists of $n$ left–right pairs and $n$ affine cuts. At cut
$k$, the positive side contains the left endpoint of each pair $i<k$
and the right endpoint of each remaining pair. Every inequality is strict.
The [Lean construction](../../TDCSG/Tensor/OrbitSweep.lean) is
`OrbitSweep.exists_sweep`. The [checks](../../scripts/tensor/OrbitSweep.lean)
give `universal_iff` and an example on $\mathbb N\cup i\mathbb N$.

[Independent tests](referee-report-orbit-sweep.md) · [Disk and register applications](capacity-synthesis.md)

## Selecting the two blocks

Choose a sequence of distinct points $x_i$ of $S$ and put $y_i=R(x_i)$. Write
$[a,b,d]=\det(b-a,d-a)$. Colour each increasing triple $i<j<k$
by the three signs of

$$
[x_i,x_j,y_k],\qquad [x_i,y_j,y_k],\qquad \Re(y_k-x_i).
$$

Select $\max(6,4n+1)$ indices with constant colour.
[`SweepRamsey.triples`](../../TDCSG/Tensor/OrbitSweepRamsey.lean)
uses a free ultrafilter on the naturals. Finiteness of the colours
lets us choose one that holds for successive ultrafilter choices of
the three entries. Append indices in increasing order, retaining that
colour for all triples with zero, one or two final entries still to
be chosen by the ultrafilter. Each extension imposes only finitely
many conditions. The [infinite-colour counterexample](../../scripts/tensor/OrbitSweep.lean)
colours a triple by its final index.

**Why none of the signs vanish.** A zero in any position forces
$\det(x_b-x_a,y_e-y_d)=0$ whenever $a<b<d<e$. For the first
position subtract the two areas with final indices $d,e$. For the
second subtract the two areas with first indices $a,b$. In the third
case both differences are vertical. On six selected indices numbered
from zero, write $X_{ab}=x_b-x_a$ and $Y_{ab}=y_b-y_a$. Then

$$
X_{23}\parallel Y_{45}\parallel X_{01}\parallel Y_{23}.
$$

All four vectors are nonzero, yet
$\det(X_{23},Y_{23})=|X_{23}|^2\Im u\ne0$.

## From orientations to cuts

Among the selected indices, use the first $2n$ original points, skip
one index, then take the next
$2n$ images. The skipped index supplies the middle slot for comparing
real parts across the blocks. Call the left block $P$ and the right
block $Q$. Read each block forwards or backwards so that for $i<j$
and every $k$ both $[P_i,P_j,Q_k]$ and $[Q_i,Q_j,P_k]$ are positive.
Thus every line determined by one block leaves the other strictly
on one side. This is mutual avoidance in the sense of
[Aronov et al., *Crossing Families*, §1](https://users.cms.caltech.edu/~schulman/Papers/crossing_families94.pdf#page=1).
Their finite extraction theorem assumes general position. Here either
block may be collinear.

Use the odd pairs $(P_{2i+1},Q_{2i+1})$ as links. The line oriented
from $P_{2k}$ to $Q_{2k}$ has the earlier left points and later right
points above it. The other link endpoints lie below it. Its positive
horizontal displacement lets us write the upper half-plane as
$\Im z+a_k\Re z>h_k$, exactly the convention of
[`Sweep`](../../TDCSG/Tensor/MovableCutSweep.lean).

For $n=2m$ and $m>0$, `Sweep.movable` gives one placement of $4m$
distinct endpoints before choosing any [two-switch walk](switch-synthesis.md).
Labelling those endpoints realizes exactly its visited words, with fixed
witnesses on a neighborhood of that labelled placement. A legal rotation
of order at least three supplies the required second copy on any infinite
subset of its disk in an orbit. The construction gives no bound on the
word lengths needed to reach the selected points or on the size of the
neighborhood.
