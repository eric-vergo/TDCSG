# What one registered crop determines

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**One-sided inclusion on any sufficiently large surviving disk bounds the
joint error in radius and physical offset by $C/N$.** Keep the disk centres,
units and orientation fixed. Let $T$ be the fivefold seed threshold,
$R=\sqrt{3+\varphi}$ its minimum and $R<a\le s\le r\le b$. For the
[rows](walls-orbit-row.md)
$$
A(r,x)=\{I(l):\operatorname{weight}(l)=0,\ T(2P(l)-x)\le r\},
$$
there is $C=C(a,b)\ge1$ such that for every $N\ge C$ and every $x,y,z$,
$$
A(r,x)\cap\overline B(z,N)\subseteq A(s,y)
\quad\Longrightarrow\quad r-s+|x-y|\le C/N.
$$
The direction matters. At equal offsets the reverse inclusion holds on
the whole plane. The bounds are existential.

## Translation and measurement error

Suppose $T(x)\le r$ and $T(y)\le s$. Compare chart $i$ of $x$ at $r$
with chart zero of $y$ at $s$ translated by $u$. If every occupied
source site in the disk has a translated target site within $\varepsilon$
and
$$
2(r+s+2)\varepsilon<\sqrt5,
$$
then one weight-zero label $l$ gives **exact inclusion** on the disk
after correcting $u$ to $I(l)$. Moreover
$$
|I(l)-u|\le\varepsilon,\qquad
r-s+|\operatorname{endpoint}(x,i,l)-y|\le C/N.
$$
No matching is supplied. For any two admissible pairs, the difference
$d$ of their displacement labels satisfies $|P(d)|\le r+s+2$ and
$|I(d)|\le2\varepsilon$. The [squared-length gap](../../TDCSG/Walls/StarMeterGap.lean)
against zero forces $d=0$. This argument works for any nonempty subset
of a row. See `unique_shift` and `noisy_chart_bound` in
[ChartMarginNoise](../../TDCSG/Walls/ChartMarginNoise.lean).
For $b=4$, independent errors of $1/32$ in two explanations of shared
readings suffice. Coverage is required on the true source crop
([`reported_points`](../../scripts/walls/ChartMargin.lean)).

## Why the margin is linear

Above a cutoff, the finite word test makes $T$ a continuous selection
of finitely many distances. For any unit direction $v$,
[`exists_patch`](../../TDCSG/Walls/ChartMarginPatch.lean) finds an arc
where $T$ locally equals one distance and the outward normal has positive
component along $v$. The uncountable frontier avoids the finitely many
crossings and perpendicular normals. Negation chooses the sign.

Take $x-y=hv$. Near coincidence move inward along this normal by a small
multiple of $r-s+h$. Projection gives a strict excess on the second
test. Away from coincidence the [strict witness](../../TDCSG/Walls/OrbitRowBasic.lean)
persists locally. Compactness, retaining $v$ at $h=0$, and a separate
large-shift estimate give [`exists_margin`](../../TDCSG/Walls/ChartMarginUniform.lean)
with clearance $\kappa\min(1,r-s+h)$ on both sides. The threshold is
1-Lipschitz. [Paired rounding](../../TDCSG/Walls/StarMeterCrop.lean)
therefore finds a strict mismatch in the chosen ball once the clearance
beats its physical error. See `exists_label`, `row_bound`, `occupied` and
`chart_bound` in [ChartMarginInverse](../../TDCSG/Walls/ChartMarginInverse.lean).

Compare [Koivusalo and Walton on patch acceptance domains](https://arxiv.org/pdf/1907.13382#page=6)
and [their density theorem, 5.8](https://arxiv.org/pdf/2012.00591#page=32).
Here the observed plane carries $I$, the window lies in the physical
plane, and both its radius and its offset can vary. The proof uses local
circular arcs and allows singular contacts.

## Registration and limits

The [Lean tests](../../scripts/walls/ChartMargin.lean) give three distinctions.

1. With $u$ fixed, one-sided noisy matching on arbitrarily large balls
   forces $r=s$ and an exact endpoint for a single corrected label
   (`noisy_alignment_iff`). The balls may be disjoint. At a common observation
   radius, allowing one such $u$ is equivalent to a motion of slope
   $\operatorname{dir}(i)$ when both seed thresholds are strictly below
   the motion radius (`motion_iff`). Compare
   [`five_chart_iff`](../../TDCSG/Continuation/ReturnGermLimitFive.lean).
   If the shift can depend on the crop, even exact matches at every index
   can coexist with failure of every slope (`varying_shift`).
2. Put $\delta=1/(1000N^2)$ for $N\ge1$. All five crops centred at zero
   for the origin at four persist throughout $|x|\le\delta$ and
   $4+\delta\le r\le4+2\delta$ ([`five_crops`](../../TDCSG/Walls/ChartMargin.lean)).
   A new contact would contradict the squared-length gap against four.
   The optimal exponent between one and two is open.
3. The strict margin degenerates as $r$ approaches $R$ even for a unit
   shift. Uniform occupancy of arbitrary row crops for $R<r\le b$
   is equivalent to $\{T\le R\}$ having interior (`occupied_iff`).
   If its interior is empty, arbitrarily large empty crops occur even
   for strict seeds (`empty_chart`). The interior question remains open here.

**Next test, unproved.** Choose a tangent parallel to a projected label.
Reserve half the internal ball for a correction along that tangent.
After rounding inward by order $1/N$, the distance back to the circle
along the tangent should be of order $1/\sqrt N$. Try rounding that
scalar displacement to order $1/N$ using the real trace of a label.
Curvature could then reduce the radial error to order $N^{-3/2}$.
