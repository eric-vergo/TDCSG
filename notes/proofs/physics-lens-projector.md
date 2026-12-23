# Two-site confidence for any area qubit

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $R$ be the fivefold critical radius. Take finitely many distinct
radii $r_i>R$. Encode a qubit by any complex linear isometry into the direct
sum of $L^2(\mathbb C,dx)$ over those sectors. Write $P_a$ for the
occupation projection at physical input $2P(a)$ of a weight-zero label,
and $I(a)$ for its internal site. The hit probability on a unit logical
input $u$ is $J_u=\|P_a P_b Vu\|^2$.

There is one orthonormal logical pair $v,w$ such that for every
$\varepsilon>0$ and separation bound $L$ there is a displacement
$b-a$ with $|I(b)-I(a)|>L$. For every internal erasure set with
arbitrarily large holes, the pair can then be placed outside the erasure
with
$$
J_v>0,\qquad J_w<\varepsilon J_v,\qquad
\frac{J_v}{J_v+J_w}>\frac{1}{1+\varepsilon}.
$$
With equal priors the posterior probability of $v$ given a hit has
supremum one. The displacement may depend on the encoder, tolerance
and separation. Only the base site needs to adapt to the erasure.
[`exists_likelihood`, `exists_confidence`, `confidence_lub`](../../TDCSG/Physics/LensProjector.lean)
use the conditional probability criterion of
[Croke et al.](https://arxiv.org/pdf/quant-ph/0604026#page=1)
with the allowed events restricted to two-site occupation.

## How the lens isolates a sector

Let $H_i$ be the closure of the strict threshold sublevel. The closed
window differs from $H_i$ by finitely many points. For physical inputs
$y-p,y+p$, [`read_lens`](../../TDCSG/Physics/LensProjectorRead.lean)
writes the reading of an integrable density as
$$
\sum_i\int_{A_i(p)}f_i(y-x)\,dx,
\qquad A_i(p)=\{x:x-p,x+p\in H_i\}.
$$
The overlap area is a window covariogram, as in
[Baake and Grimm, equation 9](https://arxiv.org/pdf/math/0610411#page=4).
Here the observer also varies the midpoint $y$ and retains the density
inside the integral.

Choose a sector of largest radius carrying signal, and let $m$ maximize
the norm on its $H_i$. Symmetry gives diameter $2|m|$. Strict growth
of diameter lets a chord approaching this length exclude every smaller
sector. The parallelogram identity gives $|x|^2\le |m|^2-|p|^2$ in
the remaining lens. Choosing $p$ strictly inside the window makes
the lens have positive area. The admissible choices form an open
region, so relative density supplies a label with $p=P(b-a)$ and
arbitrarily large internal displacement.
[`closed_ae_strict`, `exists_lens`](../../TDCSG/Physics/LensProjectorGeometry.lean)

For any Banach-valued integrable $f$, translations are continuous in
$L^1$. Fubini then gives, for every measurable $A$ inside a sufficiently
small ball about zero,
$$
\left\|\int_A f(\cdot-x)\,dx-|A|f\right\|_1\le |A|\varepsilon .
$$
For real $f$ positive on a set of positive area, $\int |f|+\int f>0$.
A nonpositive average everywhere would violate this bound for small
enough $\varepsilon$ and positive $|A|$.
[`average_error`, `positive_average`](../../TDCSG/Physics/LensProjectorAverage.lean)
allow arbitrarily thin lenses. Continuity in $y$ gives an open region
of positive readings. Relative density again places the base site so
that both internal endpoints fit in one hole.
[`exists_positive_read`, `eq_zero_of_read_zero`](../../TDCSG/Physics/LensProjectorRead.lean)
also give uniqueness for complex integrable sector densities by testing
both signs of the real and imaginary parts.

## A fixed basis and two limits

Push area forward by the pair of complex basis amplitudes on the largest
occupied sector. Almost every amplitude pair belongs to the support
of this measure, so there is a nonzero support point. Its two entries
define a linear functional on the logical qubit. Choose a unit vector
$w$ in the kernel and an orthogonal unit vector $v$. For every positive
$\varepsilon$, continuity in the two entries gives a neighbourhood
where $\varepsilon |Vv|^2-|Vw|^2>0$. Its preimage has positive area,
so the signed test applies.
[`exists_direction`](../../TDCSG/Physics/LensProjectorDirection.lean)
requires no continuity of the original amplitudes.

By [`exists_not_restores`](../../TDCSG/Physics/LensProjector.lean),
copying just this joint bit to the environment can defeat every
isometric syndrome decoder. The erasure restricts which probes can be
chosen. The channel itself copies the bit and retains the projected
state, as in the [site decoder](physics-site-decoder.md). Erasing a
region of a tiling, as considered by
[Li and Boyle](https://arxiv.org/pdf/2311.13040#page=3), is a different
channel.

The [Lean controls](../../scripts/physics/LensProjector.lean) give two limits.

1. In a separated area code, the normalized sum and difference of the
   two basis states have identical probabilities at every pair
   (`blind_basis`). A prescribed pair can therefore remain hidden.
2. At any two fixed distinct radii above $R$ and every $\delta>0$,
   a code correcting every individual occupation bit can have
   $J_u<\delta$ for every unit input and every pair
   (`no_uniform_floor`). Convolving the complementary densities with
   a common large disk indicator keeps the numerator of the profile
   bounded while its normalizing mass grows with the disk area. The
   same code still has confidence supremum one for a suitable basis.

The theorem leaves open when a specified encoder attains confidence
one on an actual hit and how large a hit probability it can offer at
a prescribed confidence. The [swapped code](physics-two-sites.md)
gives examples with exact attainment.
