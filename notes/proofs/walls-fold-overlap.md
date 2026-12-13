# The overlap test detects the necklace threshold

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

[Folding](walls-folding.md) gives orbit agreement at and above the necklace
radius $S$. [FoldOverlap](../../TDCSG/Walls/FoldOverlap.lean) proves sharpness
even when both addresses have weight two and refer to **the same input**.

In either one-sided tiling let $h$ be the shallow centre and set
$a=h+e_3$, $b=h+e_2$. Write $p=i\tan(π/5)$ for the upper necklace
corner. At $x=2P(a)+1+p$, the chart values are

$$f_a(x)=p,\qquad f_b(x)=p+2(ζ^3-ζ^2)=-\sqrt5\,p.$$

Indeed the first clockwise turn about $-1$ carries $p$ to $-p$, giving
$ζ(1-p)=1+p$. Thus $ζ^3-ζ^2=(ζ^2+ζ^3)p=-φp$.

The second value is on the imaginary axis, with squared distance
$26-10\sqrt5$ from each disk centre. Both addresses are valid for
$r\ge2$. For $2\le r<S$, the [necklace orbit](../../TDCSG/Supercritical/Necklace.lean)
of $p$ consists of two pentagons. Every vertex lies at distance
$\sqrt5-1$ from at least one disk centre, strictly less than either
distance for the second value. Hence the two outputs lie in distinct
orbits.

Below two there is no complete coverage. At any radius, the conjunction of
complete coverage and orbit agreement on every overlap is therefore
equivalent to $r\ge S$.
