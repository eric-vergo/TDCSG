# A unique three-point pattern invisible to pairs

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For the fivefold closed action at
$$
r=\frac{18+\varphi}{4},\qquad x=-1-r,
$$
**every occupied pair in chart zero recurs with bounded gaps, but
one occupied triple occurs exactly once.** The chart is nonrepetitive.
The conclusion concerns translations of occupied sites without absence
tests. The [pair gap](../../TDCSG/Walls/StarTriangle.lean) is witnessed
in one chart of one infinite orbit.

## Geometry

Write $\zeta=\exp(2\pi i/5)$, $v=2(\zeta-\zeta^4)=iy$, so
$y^2=8+4\varphi$. Use the three weight-zero labels
$0$ and $\mathrm{cosetOffset}\pm(e_1-e_4)$. Their physical
displacements are $0$ and $10\pm v$. The observed triple consists
of their internal projections.

[StarTriangleGeometry](../../TDCSG/Walls/StarTriangleGeometry.lean)
shows that the only possible physical base at $r$ is $x$.
If a base $p$ works, $\Re p\ge -1-r$. Both shifted sites have positive
real part, so the right disk contains each. Averaging the two squared
distance bounds gives
$$
(\Re p+9)^2+(\Im p)^2\le r^2-y^2=(8-r)^2.
$$
Since $\Re p+9\ge 8-r>0$, equality forces $p=-1-r$. At this base
the first site touches the left disk, the other two touch the right
disk, and all three are accepted because $r$ exceeds the necklace
threshold. The first site alone requires $r$ at this fixed base.
Uniqueness and injectivity of the weight-zero projection then force
the internal translation to vanish.

## Why no pair attains this radius

Above the necklace threshold the closed sublevel equals the disk union.
For two sites with displacement $2P(a)$ and assigned centres $c,d$
in $\{-1,1\}$, the two disk inequalities give the lower bound
$\lvert P(a)+(c-d)/2\rvert$. At a pair minimum above the threshold
this is sharp, by placing the sites symmetrically about their assigned
centres. The expression inside the modulus is an algebraic integer,
hence so is its squared modulus. See
[PairPrice.integral_sq](../../TDCSG/Walls/StarTrianglePair.lean).

Here $q=r^2=(325+37\varphi)/16$ satisfies
$687q-16q^2=116281/16$. An integral $q$ would make that rational
number an integer. Thus no pair attains $r$, and three is the least
number of labels realizing this [placement minimum](walls-star-exception.md).
Each occupied pair therefore admits a cheaper placement. Its internal
copies have bounded gaps in every chart of every infinite seed at $r$.

Run `lake env lean scripts/walls/StarTriangle.lean` for the
[controls and axiom checks](../../scripts/walls/StarTriangle.lean). Every
proper subset of the displayed triple is strictly cheaper, and every
larger radius gives bounded gaps for the full triple. At $r$ a single
other seed has five repetitive charts, all missing the triple yet
receiving every occupied pair. Pair minima occur arbitrarily close
on either side of $r$. Whether some exceptional radius requires more
than three occupied sites remains open here.
