# Where the two Penrose limits disagree

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

At observer $9$, the four consecutive observations recover the unit-edge
Penrose vertex sets $S_0$ and $S_1$ at even and odd stages, respectively.
They differ at $1$, which belongs to $S_1$. All differing vertices lie on
twenty fixed physical lines. Every closed disk of radius $R$ contains at
most $40(\lfloor 2R/\delta\rfloor+1)$ differing vertices for a constant
$\delta>0$ independent of the disk. Disks of arbitrarily large radii on
the positive real ray have identical vertex patches and identical
collections of rhombs meeting the disk.
[Observer extraction](walls-observer-penrose.md) ·
[Line equations and witness](../../TDCSG/Walls/PenroseDefect.lean) ·
[Counting bound](../../TDCSG/Walls/PenroseDefectCount.lean) ·
[Vertex and rhomb patches](../../TDCSG/Walls/PenroseDefectPatches.lean)

## Which labels can change?

Write $P(a)=\sum_j a_j\zeta^j$ and $P^*(a)=\sum_j a_j\zeta^{2j}$.
The layers of weights $1,2,-2,-1$ use pentagon scales
$c\in\{1,-\varphi,\varphi,-1\}$ in that order. Two labels with the same
physical projection differ by a constant label, so their weights differ
by a multiple of five. The four selected weights give unique labels.

For a fixed label in its layer, each normalized half-plane test varies
affinely with the positive real displacement parameter. If the test has
nonzero margin at zero, its sign eventually has the same value for either
parity. A differing vertex therefore has an internal label on a
supporting line. Put $\psi=1-\varphi$. For each $j$ there are integers
$m,n$ such that

$$
2\operatorname{Re}(P^*(a)\bar\zeta^{2j})=m+n\psi,
\qquad
2\operatorname{Re}(P(a)\bar\zeta^{j})=m+n\varphi.
$$

For one basis direction this follows from the three doubled real parts
$2,\varphi-1,-\varphi$. Addition gives the formula for arbitrary labels.
On an internal supporting line the first component equals $-\varphi c$.
The coefficients are unique because $\psi$ is irrational. Hence every
such point lies on a physical line

$$
2\operatorname{Re}(z\bar\zeta^j)=-\psi c',
\qquad c'\in\{1,-\psi,\psi,-1\},\quad 0\le j<5.
$$

The weight-one label $e_0$ projects to $1$ in both planes. It sits at a
vertex of its internal pentagon, with tight normals $\zeta^2,\zeta^3$.
Both normals have real part $-\varphi/2$. A negative real displacement
enters the two tight half-planes, and a positive displacement violates
them. Thus testing membership at $1$ reads stage parity for every late
enough four-observation patch at every positive disk radius.

## Counting and local readout

Choose $\delta$ to be the smaller of the positive separations of the two
Penrose sets. On each line, rotation to the normal coordinates makes the
imaginary coordinate preserve distances along the line. Inside a disk of
radius $R$ its range has length at most $2R$. Each half-open interval
of width $\delta$ can contain at most one point from each parity, giving
the bound above.

A line has $|\operatorname{Re}(z\bar\zeta^j)|\le1/2$ and
$|\operatorname{Re}(\zeta^j)|\ge(\varphi-1)/2$. Thus the disk of
radius $R+4$ around $t>0$ misses every defect line when
$t(\varphi-1)/2>R+4+1/2$. The extra four units suffice for all corners
of unit rhombs meeting the radius-$R$ disk. The unmarked tile patches
on such disks give no parity information, even though an anchored
unit disk reads it exactly at $1$.

For the unweighted vertex combs, the bound also controls the difference
between their volume-normalized finite-ball pair sums. A compactly
supported test function involves only pairs at bounded separation.
Uniform discreteness bounds the number of partners for each changed
vertex, so the difference is $O(R)/R^2$ and tends to zero. Thus if
either ball autocorrelation exists, the other has the same limit
and the same diffraction. For both unweighted point sets the
[window count and Fourier argument](walls-golden-correlation.md)
prove existence of these measures. Weighted arrow decorations and
fidelity under a specified erasure distribution remain separate questions.
