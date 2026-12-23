# Norm separation of half-weight readings

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For Dirichlet characters $\chi,\psi$ of positive levels $N,M$, write
$R(\chi)=\operatorname{Re}\sum_{j\ge1}\chi(j)2^{-j}$,
$D_N=2^N-1$, $H=\operatorname{lcm}(D_N,D_M)$ and
$\delta=R(\chi)-R(\psi)$. If $\delta\ne0$, then
$$
|\delta|\ge H^{-d}.
$$
One can take $d$ to be the degree of any common number field containing
both rows' real digits, or the degree of the minimal polynomial of
$\delta$ itself. The latter form applies to every pair of unequal
readings without a supplied field. See `reading_gap` and
`reading_gap_minpoly`. [Lean proof](../../TDCSG/Continuation/ReadingNorm.lean)

Multiplying the periodic series by $D_N$ gives the finite numerator
$\sum_{j=1}^N 2^{N-j}\operatorname{Re}\chi(j)$. Twice a real digit
is the sum of a root of unity and its conjugate, or zero, and is
integral over $\mathbb Z$. For $N>1$ the last digit vanishes, so every
surviving weight supplies the factor of two. At level one the reading
is 1. Each embedding of the digit field extends across a root of unity,
so the conjugate real digit is again the real part of a root of unity
or zero. The first digit is 1 and all following digits have magnitude
at most 1. The conjugate numerators therefore lie in $[0,D_N]$.
[Period numerator](../../TDCSG/Continuation/ReadingNormDigits.lean)

Scaling both numerators to $H$ gives the nonzero algebraic integer
$H\delta$, with every conjugate bounded by $H$ in magnitude. Its norm
is a nonzero integer, so the identity factor and the remaining $d-1$
factors give $1\le H^d|\delta|$. For the exponent given by $\delta$
itself, adjoin the real digits and extend each embedding of
$\mathbb Q(\delta)$ into $\mathbb C$ to the common field. The same
conjugate estimates apply to the difference. [Lean proof](../../TDCSG/Continuation/ReadingNorm.lean)

At level 11, take the order-five character $\chi(2)=e^{2\pi i/5}$ and
compare it with $\chi^2$. The exact gap is $102\sqrt5/2047$, of degree
two, and the bound is $2047^{-2}$. The principal characters at levels
1 and 11 give degree one and gap $1/2047$, attaining the actual-degree
bound. Across levels up to a cap, `prime_reference_min` still gives the
exact nearest level-one comparison. The closest pair of distinct
readings can occur away from that reference. [Downstream examples](../../scripts/continuation/ReadingNorm.lean)
· [Reference minimum](holonomy-reading-precision.md)

The [full trace theorem](holonomy-full-trace.md) identifies every
midpoint row up to conjugation. For a finite
observation test, enumerate the degree-two fifth-root and twelfth-root
rows up to a common level cap. Compare the exact adjacent reading gaps
with the predicted error budget and check where the actual degree
falls below that of the common digit field.

```sh
LEAN_NUM_THREADS=2 lake build TDCSG.Continuation.ReadingNorm TDCSG.Continuation
LEAN_NUM_THREADS=2 lake env lean scripts/continuation/ReadingNorm.lean
```
