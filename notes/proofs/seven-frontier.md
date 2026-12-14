# The order-seven frontier and a lower bound

Eric Vergo and OpenAI GPT-6.3 Astra

The [frontier theorem](../../TDCSG/CriticalRadius/SevenFrontier.lean) and
[shifted-pair upper bound](../../TDCSG/Physics/Seven.lean#L85) give
$$
1.615<F_7\le 1.623576155885.
$$
Here $F_7$ is the first physical radius admitting an infinite orbit.
The lower bound uses a kernel-checked cover of one circular arc. All
numbers in the displayed inequalities are exact rationals.

## Why one arc suffices

Write $r=1.615$, $R=r/2$ and $\zeta=\exp(2\pi i/7)$. In the folded
coordinate $z$ the physical point is $2z-1$. A switch to the opposite
disk in one of the seven rotation frames sends $x$ to $\zeta^k-x$.
The switch is allowed when its result has norm at most $R$.

The [sector reduction](../../TDCSG/CriticalRadius/SevenFrontierReduction.lean)
shows that a finite set containing $z$ and closed under every allowed
switch gives a finite physical orbit. The lift takes the seven rotations
of each folded point and uses both choices of physical disk.

If $r\ge F_7$, the [attainment theorem](../../TDCSG/CriticalRadius/Attainment.lean#L177)
gives an infinite orbit starting on a disk boundary at $F_7$.
Moving that point radially to the boundary at $r$ displaces it by
$r-F_7$. The orbit transfer theorem preserves infinitude with exactly
that increase in radius. Negation, powers of the left turn and
conjugation give an infinite seed in the sector
$$
|z|=R,\qquad \Re z\ge 0.9R,\qquad \Im z\ge0.
$$
The cosine of $\pi/7$ exceeds $0.9$. This argument avoids covering the
two-dimensional lens. It gives a strict inequality because the switches
include their boundary cases.

## Checking a subarc

Use the integer scale $D=10^7$. The sector satisfies
$0\le D\Im z\le 3\,520\,700$ since $\sqrt{1-0.9^2}<0.436$.
The proof splits this interval into 32 closed subintervals with shared
endpoints. Each subinterval determines an axis-aligned rectangle by
the equation $|Dz|^2=(DR)^2$ and the sign of $\Re z$. The
[checker](../../TDCSG/CriticalRadius/SevenFrontierCheck.lean) verifies
integer inequalities for a disk of radius $\delta$ around an integer
centre that encloses the entire rectangle.

A row represents the exact affine function
$$
v(z)=\sigma z+\sum_{j=0}^6 (d_j-32)\zeta^j,
\qquad \sigma\in\{1,-1\},\quad 0\le d_j<64.
$$
The initial row has positive sign and all seven digits equal to 32.
For each of the seven possible switches a row contains either a
destination or zero.

* A destination must be an existing row with opposite sign. The two
  rows' digits must add to 64 in each coordinate, except for the
  chosen direction where they add to 65. This gives the exact switched
  point for every $z$.
* A zero entry requires a strict rejection. The [arithmetic proof](../../TDCSG/CriticalRadius/SevenFrontierArithmetic.lean)
  encloses each $D\zeta^k$ within four units of its integer approximation.
  Replacing the seed by the enclosure centre and the roots by their
  approximations changes $D(\zeta^k-v(z))$ by at most
  $\delta+4(7\cdot32+1)\le\delta+1000$. The squared integer norm
  must therefore exceed $(DR+\delta+1000)^2$ before the checker can
  omit a destination.

The [generator](../../TDCSG/CriticalRadius/SevenFrontierGenerate.lean)
uses breadth-first search to propose a table. Its choices need no
correctness assumption. Each row occupies 128 bits with seven 12-bit
destinations. The kernel checks every row in blocks of at most 128,
with all blocks looking up destinations in the same table. The
subintervals use 11,743 rows in total. Different starting points on a
given subarc share a table, even when the exact switches available to
them differ.

## Relation to algebraicity

The switch translations belong to the seventh cyclotomic field. Contacts
between a finite list of affine states and the disk boundary give polynomial
equalities over algebraic numbers. A finite trap rules out an infinite
orbit throughout a whole region of those inequalities. The certificate
therefore excludes possible critical contacts up to the lower bound.
It does not show that finitely many contacts determine the limiting
radius. Proving that last step, or a substitute for it, remains necessary
to conclude algebraicity of $F_7$ by this route.
