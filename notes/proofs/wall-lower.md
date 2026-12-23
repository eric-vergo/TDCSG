# Length lower bounds for fivefold barriers

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Let $R=\sqrt{3+\varphi}$. Fix an infinite orbit of the two fivefold
disks at a common radius $r>R$ in the model of
[Hearn, Kretschmer, Rokicki, Streeter and Vergo](https://arxiv.org/abs/2302.12950).
Suppose $D$ is closed and every component of that orbit under
paths avoiding $D$ is finite. Write $\mathcal P$ for the finite set
of prefix words in `chordPrefixes`, $P$ for its cardinality, $g_u$
for the unrestricted motion of word $u$ and $b$ for the norm of the
critical chord's direction vector. Write $\mathcal H^1$ for length
in the sense of Hausdorff measure.

The theorem `TDCSG.ThinWall.linear_length_bound` gives

$$
  2(r-R)\le P\,\mathcal H^1(D).
$$

The localized theorem `TDCSG.ThinWall.quadratic_length_bound` gives

$$
  c r^2\le \mathcal H^1\bigl(D\cap\overline B(0,r+1)\bigr)
  \qquad (r\ge R_0)
$$

uniformly over the choice of the infinite orbit. The proof uses

$$
  L=3(1+b),\qquad c=\frac{2}{(8L)^2(P+1)},\qquad
  R_0=\max\{8L,2(R+1+(1+b)+M)\},\qquad
  M=\sum_{u\in\mathcal P}\|g_u(0)\|.
$$

## Proof

If an orbit point in the open central disk avoids every bad shift,
its component closure contains the open translated critical chord.
A finite component is already closed and cannot contain that chord.
The union of the bad shift sets is closed by compactness of the
parameter interval, so coverage extends from orbit points to the
entire closed central disk. This is `closedBall_subset_badShifts`.
The dynamical inputs are `chord_subset` and `strictSublevelClosure_subset_closure_orbit`.

For each ball of shifts of radius $\rho$ centered at $z$ inside
the central disk, use its diameter perpendicular to the chord.
Pulling back a prefix's global isometry and projecting orthogonally
recovers the shift coordinate from any point where the shifted prefix
segment hits $D$. Every such point lies within $\rho+b$ of $g_u(z)$.
The diameter interval is therefore covered by the projections of
these portions of $D$. Each projection is $1$-Lipschitz and its
real Hausdorff length agrees with Lebesgue measure. This proves
`diameter_le_sum_prefix_lengths`. Applying it to the full central
disk and bounding each portion by the total length gives the
linear bound.

For the quadratic estimate take unit balls with centers on an
$n\times n$ square grid at spacing $L$, where $n=\lfloor r/(4L)\rfloor$.
The centers have norm at most $r/2$. The choice of $R_0$ places
every unit ball in the central disk and every image ball of radius
$1+b$ in the disk of radius $r+1$. For each fixed prefix these
image balls are pairwise disjoint, so the sum of their portions of
$D$ is bounded by the length of $D$ inside the disk of radius $r+1$.
The theorem `packing_length_bound` sums the local estimates and bounds
the contribution from each prefix to give

$$
  2n^2\le P\,\mathcal H^1\bigl(D\cap\overline B(0,r+1)\bigr).
$$

Since $r\ge8L$, the grid has $n\ge r/(8L)$. This gives the claimed
constant even with $P+1$ in the denominator.

## Verification and open questions

[WallLowerLocal](../../TDCSG/Walls/WallLowerLocal.lean) proves the
coverage and projection estimates.
[WallLower](../../TDCSG/Walls/WallLower.lean) proves the packing and
quadratic estimates. [WallLower.lean](../../scripts/walls/WallLower.lean)
imports only `TDCSG` and checks the linear bound one unit above criticality,
an infinite component after removing the origin, and the quadratic bound
in an actual infinite zero orbit for every sufficiently large radius.
The printed axiom checks list only `propext`, `Classical.choice`
and `Quot.sound`.

The exact leading coefficient and the price close to criticality remain open.
A test of the coefficient would first count distinct global prefix motions
and compare the estimate from separated unit balls with the estimate from
other sizes of shift balls.
