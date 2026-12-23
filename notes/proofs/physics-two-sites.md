# Two occupied sites reveal a logical letter

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

In the swapped area code with radii $r<s$, each physical occupation bit
can be copied to the environment and corrected on its own. The conjunction
of two occupation bits can reveal a logical basis letter without copying
the radius sector. In Lean, `event` is the product of the two commuting
site projections. By `event_channel` and
[`channel_iff_isometry`](../../TDCSG/Physics/SiteDecoderChannel.lean),
copying the binary event gives an isometry into the receiver and flag
registers before the flag is discarded. [Area code](physics-diffuse-window.md) ·
[Two-site operator](../../TDCSG/Physics/TwoSitesBasic.lean)

Let $K_u$ be the closed threshold sublevel at radius $u$, let
$M=|K_r|+|K_s|$, and put $r_0=r,\ r_1=s$. The probability of both
sites $0,z$ being occupied on basis state $k$ is
$$
J_k(z)=\frac{|K_r\cap(z-K_{r_k})|}{M}.
$$
An occupied origin selects the sector indexed by $k$ and leaves the
unnormalized offset density $\mathbf 1_{K_r}/M$ there. The second site
tests whether $z-x\in K_{r_k}$. Symmetry identifies the equal-window
numerator with the covariogram, the overlap area of a set with its
translate. [Lean formula](../../TDCSG/Physics/TwoSitesBasic.lean) ·
[Averkov and Bianchi on covariograms](https://arxiv.org/abs/0711.0572)

## The exceptional pair

The weight-zero label `cosetOffset` has internal coordinate $5$ and
physical displacement $10$, the positive orientation of the exceptional
pair. At $r=4,\ s=5$, the false overlap is the singleton $\{5\}$.
The true overlap contains the radius-$1/2$ disk about $9/2$. The sum
of the window areas is at most $82\pi$, so $J_0(10)=0$ and
$J_1(10)\ge 1/328$. At $s=14$, $J_0(10)$ is still zero and
$J_1(10)$ reaches the occupied-origin probability. Given an occupied
origin, the second bit then identifies the logical basis letter.
[Exceptional pair](inverse-plates.md) ·
[Lean certificates](../../TDCSG/Physics/TwoSites.lean)

At radii $4,5$, `not_restores_four_five` rules out exact recovery by a
receiver isometry with arbitrary syndrome when the environment copies
the conjunction. The copied event would have to have the same
probability on both logical basis states, by the scalar-compression
criterion for a copied projection. [Decoder model](physics-site-decoder.md) ·
[Knill and Laflamme](https://arxiv.org/abs/quant-ph/9604034)

## Distinct radii and distant internal labels

For $0<|z|\le s-r$, thickening and symmetry give $J_1(z)=p(0)$, where
$p(0)$ is the occupied-origin probability. The equal-window overlap has
strictly smaller area than $K_r$. If the areas agreed, almost every point
of $K_r$ would stay in it under translation by $-z$, and iterating would
contradict boundedness and positive area.
[Small displacements](../../TDCSG/Physics/TwoSites.lean)

For every pair of distinct radii in the swapped code there is also a
weight-zero label $a$ with arbitrarily large internal norm for which
$J_0(2P(a))=0<J_1(2P(a))$. Here $P$ is the physical projection
before rescaling by two. A physical displacement just beyond twice the
maximum norm in the smaller strict-window closure excludes all but
finitely many offsets for letter $0$. The larger window leaves room for
an open set of accepted offsets for letter $1$. Relative density in the
internal plane gives a label with physical displacement in the open set
of witnesses. The first probe remains at the origin. Physical distances
above $r+s+2$ exclude simultaneous occupation on either letter.
[Distant separation](../../TDCSG/Physics/TwoSitesDistant.lean) ·
[Lean controls](../../scripts/physics/TwoSites.lean)

The public Lean checks exercise code existence, both separate decoders,
the binary copy, the exceptional geometry, saturation, arbitrarily close
radii, the repeated-site and large-physical-distance controls, and the
decoder obstruction. Their axiom checks use `propext`, `Classical.choice`
and `Quot.sound`. Replay with `lake env lean scripts/physics/TwoSites.lean`.
