# How accurately must we read a character?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For a Dirichlet character of positive level $N$, set
$R(χ)=\operatorname{Re}\sum_{j\ge 1}χ(j)2^{-j}$ and $D_N=2^N-1$.
The [half-weight theorem](holonomy-twelfth-carry.md) identifies a row
with values in the twelfth roots or zero up to one global complex
conjugation. Here the row lists values at all natural numbers. Different
levels may encode the same row.

## Separation and noise

For two such rows at levels $N,M$, let $H=\operatorname{lcm}(D_N,D_M)$.
If they differ even after conjugation, then
$$
|R(χ)-R(ψ)|\ge H^{-2}.
$$
Thus one observed real number determines at most one row up to
conjugation among candidates fitting it to error strictly below
$1/(2H^2)$ for each pair. With both levels at most $B$, the uniform
error allowance $2^{-(4B+1)}$ works even with equality. These are
uniqueness statements. They give no search cost.

The thirteen input symbols give seven doubled real digits $A+Bs$.
They are $0,\pm1,\pm2,\pm s$, where $s$ is the trace of a primitive
twelfth root and $s^2=3$. In [ReadingPrecision.lean](../../TDCSG/Continuation/ReadingPrecision.lean),
`forward_center` uses $|A|+2|B|\le 2$. The first digit is 2, so after $k\ge 1$
terms the integer sums $F,G$ with weights $2^{k-j}$ satisfy
$|F-2^k|+2|G|\le 2^k-2$.

The last digit at $N>1$ vanishes. Cancelling the resulting factor
of two in $2D_N R(χ)$ leaves integral coordinates. At level one
the reading is 1. In both cases `reading_coordinates` gives
$D_N R(χ)=a+bs$ with $|2a-D_N|+4|b|\le D_N$.
Scale both rows to $H$ and subtract. The conjugate of the resulting
$u+vs=H(R(χ)-R(ψ))$ has magnitude at most $|u|+2|v|\le H$.
The integer $u^2-3v^2$ is nonzero, proving the bound.
See `gap_of_dvd`, `reading_gap`, `noisy_recovery` and `capped_recovery`.

## Exact minimum from the level-one reference

Let $p$ be the largest prime at most $B$. Among **all** characters at
levels $2\le N\le B$, the smallest gap down from the level-one reading
is $1/(2^p-1)$. For any prime $q$ dividing $N$, the principal character
at $q$ dominates the real part of every coefficient term by term.
Its gap is $1/(2^q-1)$ by [prime_gap](../../TDCSG/Continuation/TwelfthGap.lean).
Taking $q\le p$ proves the lower bound, and the principal row at $p$
attains it. See `le_principal_of_dvd` and `prime_reference_min`.

The reciprocal $2^p-1$ is also a [closed star chain](physics-doubling-tensor.md)
exponent. For that exact exponent, `prime_chain_min` proves that the
least number of entries is $6p-2$. Pure doubling attains it. The common
quantity is the exponent. This comparison gives no tensor measurement
of the character.

The [public import checks](../../scripts/ReadingPrecision.lean) cover
levels 3 and 6 at error below $1/7938$, and the cap 256 with $p=251$
and 1504 entries. Run

```sh
lake build TDCSG.Continuation.ReadingPrecision
lake env lean scripts/ReadingPrecision.lean
```

At cap four, the nearest reference comparison has gap $1/7$.
The [nonprincipal rows at three and four](../../scripts/ReadingPrecisionControl.lean)
give the smaller gap $4/35$. Run `lake env lean scripts/ReadingPrecisionControl.lean`.
For a given level cap, finding the sharp minimum over all pairs of
distinct readings remains open in general. With no cap, the prime
examples approach zero, so there is no smallest positive gap.
**Next test, conjectural.** In a common real cyclotomic field of degree
$d$, test whether the last digit makes $HR$ integral and the first
keeps all conjugates of $R$ in $[0,1]$, giving $H^{-d}$ separation
for unequal readings independently of row identification.
