# Rational displacement rank of planar torus marks

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Let $a,b\in\mathbb R$ with $1,a,b$ linearly independent over $\mathbb Q$. For
$p,v,w\in\mathbb C$, set
$$
x_n=p+\{na\}v+\{nb\}w,\qquad u=av+bw.
$$
For every strictly increasing $f\colon\mathbb N\to\mathbb N$, the jumps
$x_{f(i+1)}-x_{f(i)}$ span $\operatorname{span}_{\mathbb Q}\{v,w,u\}$.
If $v,w$ are real-linearly independent, this rational span has dimension
three and the marks are injective. These are `CubicTorus.span_jumps` and
`CubicTorus.full`. [Lean proof](../../TDCSG/CriticalRadius/CubicTorusRank.lean)

## Span on a subsequence

Expand $x_n-p=nu-\lfloor na\rfloor v-\lfloor nb\rfloor w$. This puts every jump
in the indicated span. For the reverse inclusion, let $L$ be a rational linear
functional vanishing on the jumps. Write $A=L(u)$, $C=L(v)$, and $D=L(w)$.
The values $L(x_{f(i)}-p)$ are constant, say $c$. The expansion gives
$$
f(i)(A-aC-bD)=c-\{f(i)a\}C-\{f(i)b\}D.
$$
The right side has absolute value at most $|c|+|C|+|D|$, while $f(i)\ge i$.
Thus $A-aC-bD=0$, and independence of $1,a,b$ gives $A=C=D=0$.
If any generator lay outside the jump span, its nonzero class in the rational
quotient would admit a rational functional taking value one there.
Pulling back this functional gives the contradiction.

For the frequency of visits to boxes along the full sequence, see Weyl's
equidistribution theorem. [Weyl, 1916](https://doi.org/10.1007/BF01475864)

## Dimension and injectivity

A rational relation $qv+rw+tu=0$ yields $q+ta=r+tb=0$ by independence of $v,w$
over $\mathbb R$. Independence of $1,a,b$ then forces $q=r=t=0$.
In the expansion of $x_i-x_j$ the coefficient of $u$ is $i-j$. Independence
of the three generators therefore makes any equality of marks imply $i=j$.

The downstream checks use the concrete order-seven slope $\alpha$ from
`CubicItinerary`, the pair $(\alpha,\alpha^2)$ and sides $(1,\mathrm i)$.
They check rank three at the times $2^n$, the span identity with one zero side,
and failures when both slopes or both sides vanish. All checked declarations
depend only on `propext`, `Classical.choice`, and `Quot.sound`.
[Downstream checks](../../scripts/critical-radius/CubicTorusRank.lean)

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.CriticalRadius.CubicTorusRank
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true scripts/critical-radius/CubicTorusRank.lean
```
