# Uniform patch frequencies of fivefold orbit charts

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For the fivefold interior motion, let $R=\sqrt{3+\varphi}$, with
$\varphi=(1+\sqrt5)/2$, be the first common radius with an infinite orbit.
Let $T(p)=\operatorname{seedThreshold}(5,p)$ be the first common radius
at which the seed $p$ has an infinite orbit. Fix $r>R$, an eligible seed
$x$ with $T(x)\le r$, and one of the five charts. Let $K_r=\{p:T(p)\le r\}$.
For a finite set $A$ of weight-zero labels containing the zero label, put
$K_r(A)=\{p:p+2P(a)\in K_r\ \text{for all}\ a\in A\}$.
Among occupied anchors inside a closed internal disk of radius $H$, the
fraction carrying every offset $I(a)$ tends to
$$
\frac{|K_r(A)|}{|K_r|}
$$
as $H$ grows. The convergence is uniform over eligible seeds, all five charts,
and arbitrary disk centres. If a finite set $B$ of weight-zero labels prescribes
vacancies, the numerator is the area of
$K_r(A)\setminus\bigcup_{b\in B}K_r(A\cup\{b\})$.
The disk restricts the anchor. The other sites in a patch can lie beyond its
rim. [Lean statements](../../TDCSG/Walls/PatchFrequency.lean)

The product bound for the two embeddings gives disjoint cells around
distinct labels. Each cell is a physical disk of radius $\delta$ times an
internal disk of radius $1/(4\delta)$. Its four-dimensional volume is
$\pi^2/16$, independent of $\delta$. The cells fit in the product of
thickenings of the physical window and the internal crop. A small change in
the physical shift moves only labels in a thin neighbourhood of the
window frontier. That neighbourhood has arbitrarily small area for a
compact null-frontier window. A bounded change in the internal centre
affects an annulus with area growing only linearly in $H$.
The existing two-plane rounding theorem aligns any two crops up to
those two errors. [Packing bound](../../TDCSG/Walls/PatchFrequencyBasic.lean),
[uniform comparison](../../TDCSG/Walls/PatchFrequencyUniform.lean)

To identify the common ratio, integrate the counts for a window $W$
over physical shifts $-p$ with $p\in U$. This integral equals the counts
for $U$ integrated over shifts from $-W$. The label $a$ contributes the
same area on either side under the reflection $p\mapsto 2P(a)-p$.
The uniform comparison lets each integrated count be replaced, with
subquadratic error, by a single count times the area of the integration
window. A nonempty interior supplies a uniform quadratic lower bound for
the denominator. The finite word-test description puts the threshold
level at $r>R$ on finitely many circles, so its finite translates give
null frontiers for the patch bodies. [Averaging proof](../../TDCSG/Walls/PatchFrequencyAverage.lean),
[window geometry](../../TDCSG/Walls/PatchFrequencyWindow.lean)

The ordered internal pair at offset $-5$ occurs exactly once in the
radius-four chart from seed five. Its frequency is zero in every chart
at four, including that chart. An actual hit detects the exceptional
orbit, while every limiting finite-patch frequency agrees with those
of a repetitive chart at the same radius. For a pattern prescribing only
occupied offsets, its frequency is positive exactly when it fits at a
strictly smaller radius. The pair therefore has positive frequency at
every radius above four. The support of the calibrated two-site
frequencies distinguishes any two different radii above $R$. Each
interval between them contains a two-site minimum, giving a pair with
zero frequency at the lower radius and positive frequency at the upper
radius. [Downstream tests](../../scripts/walls/PatchFrequency.lean)

Schlottmann's density formula, as stated in Richard's Theorem 1, gives
uniform densities for regular model sets, including the lattice
covolume factor that would cancel in these ratios. Moody gives
almost-sure uniform distribution for measurable windows with compact
closure. The Lean proof above uses the fivefold coordinates directly.
[Richard, *Dense Dirac combs in Euclidean space with pure point diffraction*](https://arxiv.org/pdf/math-ph/0302049#page=4),
[Moody, *Uniform Distribution in Model Sets*](https://doi.org/10.4153/CMB-2002-015-3)

The statements concern a fixed radius above $R$ and a fixed finite patch.
The convergence result is qualitative. A further test is to extract an
explicit error bound by combining the circle-neighbourhood area estimates
with the reciprocal physical error in the two-plane rounding theorem.
