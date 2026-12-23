# Quadratic capacity from a square of translations

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Theorem.** Take closed disks centered at $-1,1$ with orders
$m,n\ge 2$ and $L=\operatorname{lcm}(m,n)\ge 3$. Fix the seed at
zero. At every common radius $r\ge 16N+20$, for $N$ a natural number,
the orbit carries every logical dimension
$$
2\le k\le \left\lfloor N^2/16\right\rfloor
$$
at the minimum width $2k$, with $8k$ distinct sites. In particular
$r=64t+20$ suffices for dimension $t^2$ whenever $t\ge 2$ is an integer.

[GrowthGrid.fits](../../TDCSG/Tensor/GrowthGrid.lean) uses the
[affine register](capacity-synthesis.md). One encoder recovers every
disclosed single-qubit loss. The stronger geometric conclusion
`GrowthGrid.bank` chooses the sites for width $w>0$ whenever
$8w\le N^2$, before specifying a switch order or initial mask.

## Two legal directions

Write $\zeta=e^{-2\pi i/L}$. The [local translation theorem](../../TDCSG/Supercritical/Translations.lean)
`exists_local_translations_of_two_le` supplies $v\ne0$ of norm at
most eight. From any $z$ with $\|z\|+20\le r$ we can add or subtract
either $v$ or $\zeta v$. The two vectors have determinant
$\|v\|^2\operatorname{Im}\zeta\ne0$ since $L\ge3$.

Choose the sign of each vector separately to give two vectors $a,b$
of nonnegative real part. At least one real part is positive. All
$ia+jb$ for integers $1\le i,j\le N$ therefore lie strictly in the
right half-plane, even when one basis vector is vertical. Both these
points and their negatives belong to the orbit. Take $i$ steps in the
first direction and $j$ in the second, reversing both signs for the
negative endpoint. Each partial sum has norm at most $8(i+j)\le16N$,
so every step meets the local margin.

## How many directions survive?

Keep the pairs with $\gcd(i,j)=1$. A common divisor $d\ge2$ accounts
for at most $\lfloor N/d\rfloor^2$ pairs. For $N\ge2$ the union bound
discards at most
$$
N^2\sum_{d=2}^N\frac1{d^2}
\le N^2\left(\frac14+\sum_{d=3}^N
\left(\frac1{d-1}-\frac1d\right)\right)
=N^2\left(\frac34-\frac1N\right).
$$
[primitive_count](../../TDCSG/Tensor/GrowthGridCount.lean) gives at
least $N^2/4$ survivors for all $N$. Equal slopes for two survivors
force $(ij'-ji')\det(a,b)=0$. Coprimality and positivity then give
$i=i'$ and $j=j'$.

Sort the actual slopes and take $2w$ of them. Each point and its
negative form one link. In [bank_of_box](../../TDCSG/Tensor/GrowthGridDirections.lean)
the endpoint labelling for each walk is exactly the one in
[stable_antipodal](../../TDCSG/Tensor/SwitchSynthesis.lean). The
strict cut witnesses and the full menu persist under sufficiently
small independent endpoint motions. Now take $w=2k$ and apply
[Bank.fits](../../TDCSG/Tensor/CapacitySynthesisBasic.lean).
The reverse width inequality is `Fits.width`.

## Scope and checks

The [public tests](../../scripts/tensor/GrowthGrid.lean) exhibit a repeated
diagonal direction, both placements of a single half turn, and orders
five and seven. At orders four and four, radius 148 supports dimension
four at width eight and excludes width seven. The sufficient radius
and the fraction of primitive pairs need not be sharp.

At $L=3,4,6$ the [uniform upper bound](growth-upper.md) matches the
quadratic exponent. This construction uses an orbit word per endpoint.
It gives no uniform perturbation radius, preparation circuit or letter
budget. A further test is to count the primitive slopes still available
under a limit on the number of individual turns at fixed radius.
