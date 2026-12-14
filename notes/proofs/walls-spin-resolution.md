# Area and finite pixel resolution of the tenfold spin gauge

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Let $r\ge U_{10}$, let $K_r$ be the closed active core, and let $R_r$
be the core with the six exceptional closed orbits removed. The
[exact doublet decoder](walls-spin-doublet.md) uses the affine slope
from a known input site to an exact observed endpoint. Here area is
Lebesgue measure on $\mathbb C$, with completed-measurable sets allowed.
The disk tests are closed and include the overlap threshold.

## Full cycles in every positive-area patch

[SpinResolution](../../TDCSG/Walls/SpinResolution.lean) proves
`exists_full_cycle`. Every completed-measurable $A\subseteq K_r$
with positive area contains all ten vertices
$$
p_j=c+\eta^j(p-c),\qquad j=0,\dots,9,\qquad p\ne c,
$$
where $\eta=\exp(2\pi i/10)$. From $p$ an actual spin lift reaches
each $p_j$ with squared spin phase $\eta^j$. The words use the closed
disk tests and may pass through sites outside $A$.

Choose a measurable subset of $A$ with the same area and a density
point of that subset. The coset $1+L$ is dense, where
$L=\langle 2\eta^j:j\ge0\rangle_{\mathbb Z}$. For each shrinking radius
choose a centre in this coset within that radius of the density point.
The moving-centre density theorem gives a closed ball $B$ for which
$A$ fills more than $9/10$ of $B$. Rotations about its centre preserve
both $B$ and area. The union of the ten rotated complements has area
strictly smaller than $B$, and the centre has area zero. Any point
outside that union and the centre gives the decagon. The affine
intercept is $c-\eta^jc$. The arithmetic condition in
`reachableFrame_ten_iff` holds because
$$
(c-\eta^jc)+\eta^j-1=(c-1)-\eta^j(c-1)\in L.
$$

## Measurability and root colors

A gauge $u$ on an invariant domain satisfies $|u(p)|=1$ and
$u(gp)=s_G(p)^2u(p)$ for every lift $G$. In fact the next obstruction uses
only those equations at source sites of the domain. The theorem
`not_aemeasurable_restrict` applies to any completed-measurable
positive-area patch of the domain contained in $K_r$. If the gauge
agreed almost everywhere on that patch with a measurable function, then
the preimages of a half-plane selector and its complement would
partition it into two completed-measurable parts. At least one has
positive area. The vertices with slopes $1$ and $-1$ lie in that part,
yet their values are antipodes. The selector contains exactly one
member of each nonzero antipodal pair. On a single countable orbit the
gauge remains Borel for the relative topology.

The theorem `exists_root_gauge` normalizes the gauge on $R_r$ to the
ten root values by assigning phase one to a base in each orbit.
The theorem `volume_color` shows that each root color meets every
completed-measurable positive-area subset of $R_r$ in a set of
full outer measure relative to that subset. If the color had smaller
outer measure, removing its measurable hull would leave a
positive-area patch. The full cycle inside this patch has every
root value since its first vertex is root-valued.

## Classical pixels and the sharp fidelity

[SpinResolutionPixel](../../TDCSG/Walls/SpinResolutionPixel.lean)
takes a fixed active seed, a classical pixel label and the output's
two-component spin projector. A pixel must contain a nonempty
relatively open patch of the active core. The labels may be finite,
and the proof also works for arbitrary label types. For every such
pixel, `exists_opposite_lifts` gives actual outputs in it with squared
phases $1$ and $-1$, by density of each slope.

Apply those lifts to $(1,1)/\sqrt 2$ and $(1,-1)/\sqrt 2$ respectively.
The resulting spin projectors are identical, and the pixel label is
the same. Their input projectors sum to the identity. Any decoder
returning a positive semidefinite matrix of trace one on this
observation therefore has two fidelities summing to one.
The constant decoder returning half the identity has fidelity $1/2$
on every pure input. The theorem `pixel_fidelity_iff` states that
a uniform lower bound is attainable exactly when it is at most $1/2$.

The theorem `ae_exists_same_pixel_slopes` covers every countable
measurable label map with measurable singletons. For almost every seed
in the core, its own pixel contains an output with each of the ten slopes.
For each fiber and slope, consider partners obtained by rotating about a
centre in the countable coset $1+L$. The seeds without a partner of this
form constitute a measurable set. A positive-area set of such seeds
would contain a full cycle with a centre in the coset, which supplies
the missing partner.
The theorem `ae_pixel_fidelity_iff` gives the same sharp bound for almost
every active seed under this measurability hypothesis, including when
its own pixel has empty relative interior.

The observation model retains the classical label and spin projector.
It discards finer position and position coherence. The two words are
unbounded. For a finite budget, the first opposite-slope collision
inside a pixel is a concrete upper-bound test. Its dependence on
pixel size can be compared with the [word-cost results](walls-golden-cost.md).
A separate test for holographic readout is whether a retained detector
distinguishes the two records or preserves coherence between them.

## Checks at the overlap threshold

The open half-unit ball about zero lies in both closed disks at
$U_{10}$. Removing the six exceptional orbits removes a countable
set of area zero. A downstream check uses this positive-area
regular patch to obtain a decagon with ten distinct vertices, and
checks nonmeasurability and full outer measure for each root color.
For the pixel model, use a Boolean label for membership in the
half-unit ball and start at zero. The same check applies both
`exists_opposite_lifts` and the minimax equivalence at $U_{10}$.

A second Boolean check uses membership in one dense exceptional orbit.
Its complement in the core has full area and empty relative interior.
Almost every active seed lies in that complement and has all ten slopes
available within its own pixel. The sharp fidelity bound applies there.
