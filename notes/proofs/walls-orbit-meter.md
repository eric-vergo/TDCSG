# Recovering the radius from one fivefold orbit

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Fix the two centres at $-1,1$ and both rotation orders at five. Let
$T(x)$ be the least common radius at which the closed orbit of $x$
is infinite, and let $R$ be the first infinite radius. Write
$K_r=\{T\le r\}$ and $H_r=\overline{\{T<r\}}$.
An infinite orbit at $r$ has closure between $H_r$ and $K_r$.
At $R$, $H_R$ is empty and the closed orbit of zero is infinite.
Both sublevel sets are compact and invariant under negation.
[Sublevel and orbit geometry](../../TDCSG/Walls/OrbitMeterBase.lean)

For infinite orbits $A,B$ at $r<s$, every closed ball of radius
$s-r$ centred in $\overline A$ lies in the derived set $B'$.
The unit Lipschitz bound for $T$ sends the corresponding open ball
into $\{T<s\}$. Its closure is contained in $B'$ by the common
limits theorem at $s>R$. The argument allows different seeds and
$r=R$. The same thickening sends $K_r$, and therefore $H_r$, into $H_s$.
[Thickening](../../TDCSG/Walls/OrbitMeterBase.lean),
[common limits](../../TDCSG/Walls/CutDescentLimits.lean)

The diameter and every fixed width grow by at least $2(s-r)$.
For a real linear functional of operator norm one, width is the diameter
of its image. Opposite displacements of length $s-r$ increase the
projected difference by $2(s-r)$. A norming functional for each
difference transfers this to diameter. The inverse on attainable
readings is $1/2$-Lipschitz, even when one radius has multiple
attainable readings. The Hausdorff distance between the orbits, or
between their closures, is at least $s-r$.
[Width and diameter growth](../../TDCSG/Walls/OrbitMeterWidth.lean),
[inverse and Hausdorff bounds](../../TDCSG/Walls/OrbitMeter.lean)

For an observed diameter $d$ the radius is both
$$
\min\{s\ge R\mid d\le\operatorname{diam} K_s\}
\quad\text{and}\quad
\max\{s\ge R\mid\operatorname{diam}\{T<s\}\le d\}.
$$
The same formulas hold with one fixed unit directional width and
for observations of $K_r$ at $r\ge R$ or $H_r$ at $r>R$.
The sets in the minimum and maximum formulas attain their indicated
extrema, including at the first radius for closed observations.
[Radius recovery](../../TDCSG/Walls/OrbitMeter.lean)

At the necklace radius $S$, both $K_r$ and $H_r$ reach the full
closed disk union. For $R\le r<S$ the necklace point has a finite
orbit and lies in the overlap, so both sets omit it. For $r\ge S$, the
full-union diameter is $2(r+1)$ and the width in the direction of
$L$ is $2r+2|L(1)|$. The minimum width is $2r$ and occurs for the
imaginary coordinate. The Hausdorff distance between any such pair
of infinite orbits at $S\le r\le s$ is $s-r$, so all three comparison
constants are sharp. At every $r>R$ the pair
$z=\zeta^2(1+E)-1$ and $-z$ lies in the strict sublevel, where
$E=\zeta-\zeta^2$ is the critical chord endpoint. The identity
$\lVert z\rVert^2=3+4\varphi$ gives $\operatorname{diam} H_r>6$.
[Full union and diameter witness](../../TDCSG/Walls/OrbitMeterWindow.lean),
[Hausdorff equality](../../TDCSG/Walls/OrbitMeter.lean)

A finite subcloud gives a lower radius bound. If it is nonempty
and its Hausdorff distance to the orbit is at most $\varepsilon$,
applying the diameter inverse to the subcloud gives an estimate
between $r-\varepsilon$ and $r$. For a shared noisy diameter reading,
two compatible radii differ by at most half the sum of their diameter
error bounds. Sample size
alone gives no covering error. The orbit of zero at $R$ is nested
in its orbit at every greater radius, so arbitrarily large finite
subclouds can be compatible with both. Even the full eight-site
necklace orbit can occur at different radii when infinitude is dropped.
[Observation bounds](../../TDCSG/Walls/OrbitMeter.lean),
[downstream checks](../../scripts/walls/OrbitMeter.lean)

An observation of the entire infinite orbit with **any finite
set deleted** still determines $r$ by either the diameter or a
fixed unit width, even at $R$. This allows the reading to change
under deletion. Above $R$ the surviving closure still contains
$H_r$. At $R$ use the lower bound on all candidate radii.
Fixing the projection matters. For $r\ge S$ the horizontal width
at $r$ and the vertical width at $r+1$ coincide even for seed zero.
[Independent checks](../../scripts/reviews/BoundaryPolesReview.lean)

The coverage result takes a Hausdorff error as input. A uniform bound on
the number of turns needed to obtain such coverage would require a
separate test, especially near the first radius.
